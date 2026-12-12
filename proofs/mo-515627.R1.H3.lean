import OMAReductions.R_mo_515627_R1

namespace OMA.P_mo_515627_R1_H3

open OMA.S_mo_515627

/-! ### Section 1: Graph, Route, Path, and Tour combinatorics -/

lemma undirected_symm (w : ℕ → ℕ → ℝ) (x y : ℕ) :
    undirected w x y = undirected w y x := by
  simp only [undirected, min_comm, max_comm]

lemma undirected_input_eq (n : ℕ) (w : ℕ → ℕ → ℝ) {x y : ℕ} (hx : x < n) (hy : y < n) :
    undirected (fun i j => if i < n ∧ j < n then w i j else 0) x y = undirected w x y := by
  simp only [undirected]
  have h1 : min x y < n := lt_of_le_of_lt (min_le_left x y) hx
  have h2 : max x y < n := max_lt hx hy
  simp [h1, h2]

lemma undirected_input_zero_of_ge (n : ℕ) (w : ℕ → ℕ → ℝ) {x y : ℕ} (h : n ≤ x ∨ n ≤ y) :
    undirected (fun i j => if i < n ∧ j < n then w i j else 0) x y = 0 := by
  simp only [undirected]
  have hmax : ¬ (max x y < n) := by
    rcases h with hx | hy
    · exact not_lt.mpr (le_trans hx (le_max_left x y))
    · exact not_lt.mpr (le_trans hy (le_max_right x y))
  simp [hmax]

lemma abs_le_sq_add_one (x : ℝ) : |x| ≤ x ^ 2 + 1 := by
  have h : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

lemma walkCost_eq_pathCost (w : ℕ → ℕ → ℝ) :
    ∀ (x : ℕ) (ms : List ℕ) (y : ℕ), walkCost w x ms y = pathCost w (x :: (ms ++ [y]))
  | _, [], _ => by simp [walkCost, pathCost]
  | x, z :: zs, y => by
    simp only [walkCost, List.cons_append, pathCost]
    rw [walkCost_eq_pathCost w z zs y]

lemma route_cost_eq_pathCost (w : ℕ → ℕ → ℝ) (r : Route ℕ) :
    r.cost w = pathCost w r.vertices :=
  walkCost_eq_pathCost w r.start r.middle r.finish

lemma exists_route_of_length_ge_two :
    ∀ (t : List ℕ), 2 ≤ t.length →
      ∃ r : Route ℕ, r.vertices = t ∧ t.head? = some r.start ∧ t.getLast? = some r.finish
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: zs, _ => by
    induction zs generalizing x y with
    | nil =>
      exact ⟨⟨x, [], y⟩, rfl, rfl, rfl⟩
    | cons z ws ih =>
      obtain ⟨r, hr, _, hlast⟩ := ih y z (by simp)
      refine ⟨⟨x, r.start :: r.middle, r.finish⟩, ?_, rfl, ?_⟩
      · simpa [Route.vertices] using hr
      · simpa [List.getLast?_cons_cons] using hlast

lemma walkCost_reverse {V : Type*} (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u) :
    ∀ (ms : List V) (x y : V), walkCost w y ms.reverse x = walkCost w x ms y
  | [], x, y => hsym y x
  | z :: zs, x, y => by
    simp only [List.reverse_cons, walkCost]
    have haux : ∀ (as : List V) (u v t : V),
        walkCost w u (as ++ [v]) t = walkCost w u as v + w v t := by
      intro as
      induction as with
      | nil => intro u v t; simp [walkCost]
      | cons a as iha =>
        intro u v t
        simp only [List.cons_append, walkCost, iha]
        ring
    rw [haux, walkCost_reverse w hsym zs z y, hsym z x]
    ring

def routeReverse {V : Type*} (r : Route V) : Route V :=
  ⟨r.finish, r.middle.reverse, r.start⟩

lemma routeReverse_vertices_perm {V : Type*} (r : Route V) :
    (routeReverse r).vertices.Perm r.vertices := by
  have h1 : (r.vertices).reverse = (routeReverse r).vertices := by
    simp [routeReverse, Route.vertices, List.reverse_append]
  rw [← h1]
  exact List.reverse_perm r.vertices

lemma routeReverse_cost {V : Type*} (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u) (r : Route V) :
    (routeReverse r).cost w = r.cost w :=
  walkCost_reverse w hsym r.middle r.start r.finish

lemma routeReverse_completion {V : Type*} (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u)
    (a : V) (r : Route V) :
    completion w a (routeReverse r) = completion w a r := by
  unfold completion
  rw [routeReverse_cost w hsym]
  simp only [routeReverse]
  ring

lemma pathCost_append_of_getLast (w : ℕ → ℕ → ℝ) :
    ∀ (P : List ℕ) (a : ℕ) (x : ℕ) (xs : List ℕ),
      P.getLast? = some a →
      pathCost w (P ++ x :: xs) = pathCost w P + w a x + pathCost w (x :: xs)
  | [], _, _, _, h => by simp at h
  | [u], a, x, xs, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [pathCost]
  | u :: v :: us, a, x, xs, h => by
    have hlast : (v :: us).getLast? = some a := by
      simpa [List.getLast?_cons_cons] using h
    simp only [List.cons_append, pathCost]
    have hrec := pathCost_append_of_getLast w (v :: us) a x xs hlast
    simp only [List.cons_append] at hrec
    rw [hrec]
    ring

lemma pathCost_append_route (w : ℕ → ℕ → ℝ) (P : List ℕ) (a b : ℕ) (q : Route ℕ)
    (hlast : P.getLast? = some a) (hfin : q.finish = b) :
    pathCost w (P ++ q.vertices) = pathCost w P + completion w a q - w a b := by
  have hv : q.vertices = q.start :: (q.middle ++ [q.finish]) := rfl
  rw [hv, pathCost_append_of_getLast w P a q.start (q.middle ++ [q.finish]) hlast]
  have hrc : pathCost w (q.start :: (q.middle ++ [q.finish])) = q.cost w :=
    (route_cost_eq_pathCost w q).symm
  rw [hrc]
  simp only [completion, hfin]
  ring

lemma pathCost_eq_of_eq_on {w₁ w₂ : ℕ → ℕ → ℝ} {n : ℕ}
    (heq : ∀ i < n, ∀ j < n, w₁ i j = w₂ i j) :
    ∀ (t : List ℕ), (∀ x ∈ t, x < n) → pathCost w₁ t = pathCost w₂ t
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: xs, ht => by
    simp only [pathCost]
    have hx : x < n := ht x (by simp)
    have hy : y < n := ht y (by simp)
    rw [heq x hx y hy, pathCost_eq_of_eq_on heq (y :: xs) (fun z hz => ht z (by simp [hz]))]

lemma tourCost_eq_of_eq_on {w₁ w₂ : ℕ → ℕ → ℝ} {n : ℕ}
    (heq : ∀ i < n, ∀ j < n, w₁ i j = w₂ i j) :
    ∀ (t : List ℕ), (∀ x ∈ t, x < n) → tourCost w₁ t = tourCost w₂ t
  | [], _ => rfl
  | x :: xs, ht => by
    simp only [tourCost, walkCost_eq_pathCost]
    exact pathCost_eq_of_eq_on heq (x :: (xs ++ [x])) (fun z hz => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hz | rfl
      · exact ht _ (by simp)
      · exact ht _ (by simp [hz])
      · exact ht _ (by simp))

lemma walkCost_map {V W : Type*} (f : V → W) (w : W → W → ℝ) :
    ∀ (x : V) (ms : List V) (y : V),
      walkCost (fun i j => w (f i) (f j)) x ms y = walkCost w (f x) (ms.map f) (f y)
  | _, [], _ => rfl
  | x, z :: zs, y => by
    simp only [walkCost, List.map_cons, walkCost_map f w z zs y]

lemma route_cost_map {V W : Type*} (f : V → W) (w : W → W → ℝ) (r : Route V) :
    r.cost (fun i j => w (f i) (f j)) = (⟨f r.start, r.middle.map f, f r.finish⟩ : Route W).cost w :=
  walkCost_map f w r.start r.middle r.finish

lemma pathCost_map (f : ℕ → ℕ) (w : ℕ → ℕ → ℝ) :
    ∀ (t : List ℕ), pathCost (fun i j => w (f i) (f j)) t = pathCost w (t.map f)
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs => by
    simp only [List.map_cons, pathCost, pathCost_map f w (y :: xs)]

lemma map_getD_range (A : List ℕ) :
    (List.range A.length).map (fun i => A.getD i 0) = A := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]

lemma map_idxOf_eq_range (A : List ℕ) (hnd : A.Nodup) :
    A.map (fun x => A.idxOf x) = List.range A.length := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact List.Nodup.idxOf_getElem hnd i (by simpa using hi1)

lemma oracle_pullback {oracle : EdgeOracle} (horacle : validEndpoints oracle)
    (A : List ℕ) (hAnodup : A.Nodup) (hm : 2 ≤ A.length) (qfn : ℕ → ℕ → ℝ) (w_eff : ℕ → ℕ → ℝ)
    (heq : ∀ i < A.length, ∀ j < A.length, undirected qfn i j = w_eff (A.getD i 0) (A.getD j 0)) :
    let ans := oracle A.length qfn
    ans.1 < A.length ∧ ans.2 < A.length ∧
    ∃ r : Route ℕ,
      r.start = A.getD ans.1 0 ∧ r.finish = A.getD ans.2 0 ∧
      minimumOn A (fun q => q.cost w_eff) r := by
  intro ans
  obtain ⟨t, ⟨htperm, htopt⟩, hhead, hlast⟩ := horacle A.length qfn hm
  have htlen : 2 ≤ t.length := by rw [htperm.length_eq, List.length_range]; exact hm
  obtain ⟨rt, hrtv, hrthead, hrtlast⟩ := exists_route_of_length_ge_two t htlen
  have hstart : rt.start = ans.1 := Option.some.inj (hrthead.symm.trans hhead)
  have hfin : rt.finish = ans.2 := Option.some.inj (hrtlast.symm.trans hlast)
  have hmem_range : ∀ x ∈ t, x < A.length := fun x hx =>
    List.mem_range.mp (htperm.subset hx)
  have hp_lt : ans.1 < A.length := by
    apply hmem_range
    rw [← hrtv, ← hstart]; simp [Route.vertices]
  have hq_lt : ans.2 < A.length := by
    apply hmem_range
    rw [← hrtv, ← hfin]; simp [Route.vertices]
  let f : ℕ → ℕ := fun i => A.getD i 0
  let r : Route ℕ := ⟨f rt.start, rt.middle.map f, f rt.finish⟩
  have hrv : r.vertices = t.map f := by
    rw [← hrtv]
    simp [r, Route.vertices, List.map_append]
  have hrperm : r.vertices.Perm A := by
    rw [hrv, ← map_getD_range A]
    exact htperm.map f
  refine ⟨hp_lt, hq_lt, r, ?_, ?_, hrperm, ?_⟩
  · simp [r, f, hstart]
  · simp [r, f, hfin]
  · intro q hqperm
    let s : List ℕ := q.vertices.map (fun x => A.idxOf x)
    have hq_in_A : ∀ x ∈ q.vertices, x ∈ A := fun x hx => hqperm.subset hx
    have hs_map : s.map f = q.vertices := by
      simp only [s, List.map_map]
      have : ∀ l : List ℕ, (∀ x ∈ l, x ∈ A) → l.map (f ∘ fun x => A.idxOf x) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, Function.comp_apply]
          have hx : x ∈ A := hl x (by simp)
          have hidx : A.idxOf x < A.length := List.idxOf_lt_length_of_mem hx
          have hfx : f (A.idxOf x) = x := by
            simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
            exact List.getElem_idxOf hidx
          rw [hfx, ih (fun y hy => hl y (by simp [hy]))]
      exact this q.vertices hq_in_A
    have hs_perm : s.Perm (List.range A.length) := by
      rw [← map_idxOf_eq_range A hAnodup]
      exact hqperm.map (fun x => A.idxOf x)
    have hs_lt : ∀ i ∈ s, i < A.length := fun i hi => List.mem_range.mp (hs_perm.subset hi)
    have h1 : r.cost w_eff = pathCost (undirected qfn) t := by
      rw [route_cost_eq_pathCost, hrv, ← pathCost_map]
      exact (pathCost_eq_of_eq_on heq t hmem_range).symm
    have h2 : q.cost w_eff = pathCost (undirected qfn) s := by
      rw [route_cost_eq_pathCost, ← hs_map, ← pathCost_map]
      exact (pathCost_eq_of_eq_on heq s hs_lt).symm
    dsimp only
    rw [h1, h2]
    exact htopt s hs_perm

lemma swap_delete_perm {A : List ℕ} {p : ℕ} (hp : p < A.length) :
    let m := A.length - 1
    let A' := (A.set p (A.getD m 0)).take m
    A'.Perm (A.erase (A.getD p 0)) := by
  intro m A'
  have hm_lt : m < A.length := by omega
  have hgetp : A.getD p 0 = A[p] := by simp [List.getD_eq_getElem?_getD, hp]
  have hgetm : A.getD m 0 = A[m] := by simp [List.getD_eq_getElem?_getD, hm_lt]
  have hsplit_last : A = A.take m ++ [A[m]] := by
    conv_lhs => rw [← List.take_append_drop m A]
    congr 1
    have hdrop : (A.drop m).length = 1 := by simp; omega
    cases h : A.drop m with
    | nil => simp [h] at hdrop
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x = A[m] := by
          have := congrArg (fun l => l[0]?) h
          simp [hm_lt] at this
          exact this.symm
        simp [hx]
      | cons _ _ => simp [h] at hdrop
  by_cases hpm : p = m
  · subst hpm
    have hA' : A' = A.take m := by
      simp only [A', List.take_set]
      rw [List.set_eq_of_length_le (by simp)]
    rw [hA', hgetp]
    have hperm : A.Perm (A[m] :: A.take m) := by
      conv_lhs => rw [hsplit_last]
      exact List.perm_append_singleton A[m] (A.take m)
    have her := (hperm.erase A[m]).symm
    simpa [List.erase_cons_head] using her
  · have hp_lt_m : p < m := by omega
    have hA' : A' = (A.take m).set p A[m] := by
      simp only [A', hgetm, List.take_set]
    rw [hA', hgetp]
    have htake_len : (A.take m).length = m := by simp; omega
    have hget_take : (A.take m)[p]'(by omega) = A[p] := by simp
    have hsplit_p : A.take m = (A.take m).take p ++ [A[p]] ++ (A.take m).drop (p + 1) := by
      conv_lhs => rw [← List.take_append_drop p (A.take m)]
      rw [List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega), hget_take]
      rfl
    have hset_p : (A.take m).set p A[m] =
        (A.take m).take p ++ [A[m]] ++ (A.take m).drop (p + 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_set]
        by_cases h1 : i < p
        · have hne : p ≠ i := by omega
          simp only [hne, ite_false]
          have hlen1 : ((A.take m).take p ++ [A[m]]).length = p + 1 := by simp; omega
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega)]
          simp [List.getElem_take]
        · by_cases h2 : i = p
          · subst h2
            simp only [ite_true]
            have hlen1 : ((A.take m).take i ++ [A[m]]).length = i + 1 := by simp; omega
            have hlen0 : ((A.take m).take i).length = i := by simp; omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp [hlen0]
          · have hne : p ≠ i := by omega
            simp only [hne, ite_false]
            have hlen1 : ((A.take m).take p ++ [A[m]]).length = p + 1 := by simp; omega
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
    rw [hset_p]
    have hpermA : A.Perm (A[p] :: ((A.take m).take p ++ [A[m]] ++ (A.take m).drop (p + 1))) := by
      conv_lhs => rw [hsplit_last, hsplit_p]
      have p1 : ((A.take m).take p ++ [A[p]] ++ (A.take m).drop (p + 1) ++ [A[m]]).Perm
          ((A.take m).take p ++ [A[p]] ++ ([A[m]] ++ (A.take m).drop (p + 1))) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        apply List.Perm.append_left
        exact List.perm_append_singleton A[m] ((A.take m).drop (p + 1))
      refine p1.trans ?_
      have p2 : ((A.take m).take p ++ [A[p]] ++ ([A[m]] ++ (A.take m).drop (p + 1))).Perm
          (A[p] :: ((A.take m).take p ++ [A[m]] ++ (A.take m).drop (p + 1))) := by
        simp only [List.append_assoc]
        exact List.perm_middle
      exact p2
    have her := (hpermA.erase A[p]).symm
    simpa [List.erase_cons_head] using her

lemma endpoint_step_update (hES : endpointStep)
    (U P A : List ℕ) (w : ℕ → ℕ → ℝ) (a b : ℕ) (W : ℝ)
    (hsym : ∀ x y, w x y = w y x)
    (hAnodup : A.Nodup) (hAlen : 3 ≤ A.length)
    (hPlast : P.getLast? = some a)
    (hW : 0 ≤ W) (hbound : ∀ x y, |w x y| ≤ W)
    (q₀ : Route ℕ) (hq₀perm : q₀.vertices.Perm A) (hq₀fin : q₀.finish = b)
    (hq₀opt : ∀ s, s.Perm U → pathCost w (P ++ q₀.vertices) ≤ pathCost w s)
    (r : Route ℕ)
    (hrmin : minimumOn A (fun q => q.cost (shifted w (pin w a b ((6 * (A.length : ℝ) + 1) * (W + 1))))) r) :
    let a_next := if r.start = b then r.finish else r.start
    r.endsAt b ∧ a_next ∈ A ∧ a_next ≠ b ∧
    ∃ q₁ : Route ℕ,
      q₁.vertices.Perm (A.erase a_next) ∧ q₁.finish = b ∧
      ∀ s, s.Perm U → pathCost w ((P ++ [a_next]) ++ q₁.vertices) ≤ pathCost w s := by
  intro a_next
  obtain ⟨hrends, hrcmp⟩ := hES A w a b W hAnodup hW hbound q₀ hq₀perm (Or.inr hq₀fin) r hrmin
  have hrnodup : r.vertices.Nodup := hrmin.1.nodup_iff.mpr hAnodup
  have hne_ends : r.start ≠ r.finish := by
    intro heq
    have h1 : r.start ∈ r.middle ++ [r.finish] := by simp [heq]
    exact (List.nodup_cons.mp hrnodup).1 h1
  let r' : Route ℕ := if r.start = b then routeReverse r else r
  have hr'start : r'.start = a_next := by
    dsimp [r', a_next]
    split_ifs with h <;> simp [routeReverse]
  have hr'fin : r'.finish = b := by
    dsimp [r']
    split_ifs with h
    · simp [routeReverse, h]
    · exact hrends.resolve_left h
  have hr'perm : r'.vertices.Perm A := by
    dsimp [r']
    split_ifs
    · exact (routeReverse_vertices_perm r).trans hrmin.1
    · exact hrmin.1
  have hr'comp : completion w a r' ≤ completion w a q₀ := by
    have hcomp_eq : completion w a r' = completion w a r := by
      dsimp [r']
      split_ifs
      · exact routeReverse_completion w hsym a r
      · rfl
    rw [hcomp_eq]
    exact hrcmp q₀ hq₀perm (Or.inr hq₀fin)
  have hanext_mem : a_next ∈ A := by
    rw [← hr'start]
    exact hr'perm.subset (by simp [Route.vertices])
  have hanext_ne_b : a_next ≠ b := by
    dsimp [a_next]
    split_ifs with h
    · exact fun h2 => hne_ends (h.trans h2.symm)
    · exact h
  have hr'len : 3 ≤ r'.vertices.length := by rw [hr'perm.length_eq]; exact hAlen
  cases hmid : r'.middle with
  | nil =>
    simp [Route.vertices, hmid] at hr'len
  | cons x xs =>
    let q₁ : Route ℕ := ⟨x, xs, b⟩
    have hv_eq : r'.vertices = a_next :: q₁.vertices := by
      simp [Route.vertices, hr'start, hr'fin, hmid, q₁]
    refine ⟨hrends, hanext_mem, hanext_ne_b, q₁, ?_, rfl, ?_⟩
    · have h1 : (a_next :: q₁.vertices).Perm A := hv_eq ▸ hr'perm
      have h2 := h1.erase a_next
      simpa [List.erase_cons_head] using h2
    · intro s hs
      have hcost : pathCost w ((P ++ [a_next]) ++ q₁.vertices) = pathCost w (P ++ r'.vertices) := by
        rw [List.append_assoc, List.singleton_append, hv_eq]
      rw [hcost, pathCost_append_route w P a b r' hPlast hr'fin]
      have hq₀cost := pathCost_append_route w P a b q₀ hPlast hq₀fin
      have hle : pathCost w P + completion w a r' - w a b ≤ pathCost w (P ++ q₀.vertices) := by
        rw [hq₀cost]
        linarith
      exact le_trans hle (hq₀opt s hs)

lemma route_of_len_two {A : List ℕ} {b : ℕ} (hAnodup : A.Nodup) (hAlen : A.length = 2)
    (hb : b ∈ A) (q₀ : Route ℕ) (hq₀perm : q₀.vertices.Perm A) (hq₀fin : q₀.finish = b) :
    let u := A.getD 0 0
    let v := A.getD 1 0
    q₀.vertices = [if u = b then v else u, b] := by
  intro u v
  cases hA : A with
  | nil => simp [hA] at hAlen
  | cons a0 tl =>
    cases tl with
    | nil => simp [hA] at hAlen
    | cons a1 tl2 =>
      cases tl2 with
      | cons _ _ => simp [hA] at hAlen
      | nil =>
        have hlenq : q₀.vertices.length = 2 := by rw [hq₀perm.length_eq, hA]; rfl
        have hmid : q₀.middle = [] := by
          cases hm : q₀.middle with
          | nil => rfl
          | cons _ _ => simp [Route.vertices, hm] at hlenq
        have hqv : q₀.vertices = [q₀.start, b] := by
          simp [Route.vertices, hmid, hq₀fin]
        rw [hqv]
        subst hA
        have hne : a0 ≠ a1 := (List.nodup_cons.mp hAnodup).1 |> fun h => by simpa using h
        have hperm2 : [q₀.start, b].Perm [a0, a1] := hqv ▸ hq₀perm
        have hstart_mem : q₀.start ∈ [a0, a1] := hperm2.subset (by simp)
        have hqne : q₀.start ≠ b := by
          have hndq := hperm2.nodup_iff.mpr hAnodup
          simpa using (List.nodup_cons.mp hndq).1
        simp only [u, v, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hstart_mem
        rcases hb with rfl | rfl
        · simp only [ite_true]
          rcases hstart_mem with h | h
          · exact absurd h hqne
          · rw [h]
        · simp only [hne, ite_false]
          rcases hstart_mem with h | h
          · rw [h]
          · exact absurd h hqne

lemma tourCost_three (w : ℕ → ℕ → ℝ) (hsym : ∀ x y, w x y = w y x)
    (s : List ℕ) (hs : s.Perm [0, 1, 2]) :
    tourCost w s = w 0 1 + w 1 2 + w 2 0 := by
  have hlen : s.length = 3 := by rw [hs.length_eq]; rfl
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> try (simp at hlen)
  have hnd : [a, b, c].Nodup := hs.nodup_iff.mpr (by decide)
  have ha : a ∈ [0, 1, 2] := hs.subset (by simp)
  have hb : b ∈ [0, 1, 2] := hs.subset (by simp)
  have hc : c ∈ [0, 1, 2] := hs.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hab, hac⟩, hbc, _⟩
  simp only [tourCost, walkCost]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> try (omega)
  all_goals
    try rw [hsym 0 2]
    try rw [hsym 2 1]
    try rw [hsym 1 0]
    ring

lemma tourCost_rotate (w : ℕ → ℕ → ℝ) :
    ∀ (x : ℕ) (xs : List ℕ), tourCost w (x :: xs) = tourCost w (xs ++ [x])
  | x, [] => by simp [tourCost, walkCost]
  | x, y :: ys => by
    have haux : ∀ (u : ℕ) (ms : List ℕ) (v z : ℕ),
        walkCost w u (ms ++ [v]) z = walkCost w u ms v + w v z := by
      intro u ms
      induction ms generalizing u with
      | nil => intro v z; simp [walkCost]
      | cons a as ih =>
        intro v z
        simp only [List.cons_append, walkCost, ih]
        ring
    simp only [tourCost, List.cons_append, walkCost, haux]
    ring

lemma tourCost_rotate_append (w : ℕ → ℕ → ℝ) :
    ∀ (l₁ l₂ : List ℕ), l₁ ++ l₂ ≠ [] → tourCost w (l₁ ++ l₂) = tourCost w (l₂ ++ l₁)
  | [], l₂, _ => by simp
  | x :: xs, l₂, _ => by
    have h1 := tourCost_rotate w x (xs ++ l₂)
    rw [List.cons_append, h1, List.append_assoc]
    simpa [List.append_assoc] using tourCost_rotate_append w xs (l₂ ++ [x]) (by simp)

lemma tourCost_cons_route (w : ℕ → ℕ → ℝ) (hsym : ∀ x y, w x y = w y x) (a : ℕ) (r : Route ℕ) :
    tourCost w (a :: r.vertices) = completion w a r := by
  have haux : ∀ (u : ℕ) (ms : List ℕ) (v z : ℕ),
      walkCost w u (ms ++ [v]) z = walkCost w u ms v + w v z := by
    intro u ms
    induction ms generalizing u with
    | nil => intro v z; simp [walkCost]
    | cons x xs ih =>
      intro v z
      simp only [List.cons_append, walkCost, ih]
      ring
  simp only [tourCost, Route.vertices, walkCost, haux, completion, Route.cost]
  rw [hsym r.finish a]
  ring

lemma admissibleTour_of_cycleFromPath (hCFP : cycleFromPath)
    (n : ℕ) (hn : 4 ≤ n) (w : ℕ → ℕ → ℝ) (hsym : ∀ x y, w x y = w y x)
    (t : List ℕ)
    (htperm : t.Perm ((List.range (n - 1)).map (· + 1)))
    (htopt : ∀ s, s.Perm ((List.range (n - 1)).map (· + 1)) →
      pathCost (shifted w (fun v => -w 0 v)) t ≤ pathCost (shifted w (fun v => -w 0 v)) s) :
    admissibleTour n w (0 :: t) := by
  let U := (List.range (n - 1)).map (· + 1)
  have hrange : List.range n = 0 :: U := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [U, Nat.add_sub_cancel, List.range_succ_eq_map]
  have hperm0 : (0 :: t).Perm (List.range n) := by
    rw [hrange]
    exact htperm.cons 0
  refine ⟨hperm0, ?_⟩
  have htlen : 2 ≤ t.length := by rw [htperm.length_eq]; simp; omega
  obtain ⟨r, hrv, _, _⟩ := exists_route_of_length_ge_two t htlen
  have hrmin : minimumOn U (fun q => q.cost (shifted w (fun v => -w 0 v))) r := by
    refine ⟨hrv ▸ htperm, ?_⟩
    intro q hqperm
    dsimp only
    rw [route_cost_eq_pathCost, route_cost_eq_pathCost, hrv]
    exact htopt q.vertices hqperm
  have hrcomp : minimumOn U (completion w 0) r := (hCFP U w 0 r).mp hrmin
  intro s hsperm
  have h0s : 0 ∈ s := hsperm.symm.subset (List.mem_range.mpr (by omega))
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem h0s
  have hrot := tourCost_rotate_append w s₁ (0 :: s₂) (by simp)
  rw [hrot]
  have hperm_rot : (0 :: (s₂ ++ s₁)).Perm (0 :: U) := by
    rw [← hrange]
    have h1 : (0 :: (s₂ ++ s₁)).Perm (s₁ ++ 0 :: s₂) := by
      simpa [List.cons_append] using List.perm_append_comm (l₁ := 0 :: s₂) (l₂ := s₁)
    exact h1.trans hsperm
  have hrest_perm : (s₂ ++ s₁).Perm U := (List.perm_cons 0).mp hperm_rot
  have hrest_len : 2 ≤ (s₂ ++ s₁).length := by rw [hrest_perm.length_eq]; simp [U]; omega
  obtain ⟨q, hqv, _, _⟩ := exists_route_of_length_ge_two (s₂ ++ s₁) hrest_len
  have hqperm : q.vertices.Perm U := hqv ▸ hrest_perm
  rw [← hrv, tourCost_cons_route w hsym 0 r]
  have h3 : (0 :: s₂) ++ s₁ = 0 :: q.vertices := by simp [hqv]
  rw [h3, tourCost_cons_route w hsym 0 q]
  exact hrcomp.2 q hqperm

/-! ### Section 2: Compositional Hoare-Logic Framework for `Instruction` -/

lemma run_halted (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ)
    {s : Registers} (h : prog[s.pc]? = none) :
    ∀ fuel, run prog w oracle limit fuel s = s
  | 0 => rfl
  | _ + 1 => by simp [run, h]

lemma run_add (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (t₁ t₂ : ℕ) (s : Registers),
      run prog w oracle limit (t₁ + t₂) s =
        run prog w oracle limit t₂ (run prog w oracle limit t₁ s)
  | 0, t₂, s => by simp [run]
  | t₁ + 1, t₂, s => by
    rw [Nat.succ_add]
    simp only [run]
    cases h : prog[s.pc]? with
    | none =>
      rw [run_halted prog w oracle limit h]
    | some c =>
      exact run_add prog w oracle limit t₁ t₂ (advance c s w oracle limit)

def Reaches (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ)
    (s₁ : Registers) (bound : ℕ) (s₂ : Registers) : Prop :=
  ∃ t ≤ bound, run prog w oracle limit t s₁ = s₂

lemma Reaches.refl {prog w oracle limit s} : Reaches prog w oracle limit s 0 s :=
  ⟨0, le_refl 0, rfl⟩

lemma Reaches.trans {prog w oracle limit s₁ s₂ s₃ b₁ b₂}
    (h₁ : Reaches prog w oracle limit s₁ b₁ s₂)
    (h₂ : Reaches prog w oracle limit s₂ b₂ s₃) :
    Reaches prog w oracle limit s₁ (b₁ + b₂) s₃ := by
  rcases h₁ with ⟨t₁, ht₁, hr₁⟩
  rcases h₂ with ⟨t₂, ht₂, hr₂⟩
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, by rw [run_add, hr₁, hr₂]⟩

lemma Reaches.mono {prog w oracle limit s₁ s₂ b₁ b₂}
    (hle : b₁ ≤ b₂) (h : Reaches prog w oracle limit s₁ b₁ s₂) :
    Reaches prog w oracle limit s₁ b₂ s₂ := by
  rcases h with ⟨t, ht, hr⟩
  exact ⟨t, le_trans ht hle, hr⟩

lemma Reaches.step {prog w oracle limit s c} (h : prog[s.pc]? = some c) :
    Reaches prog w oracle limit s 1 (advance c s w oracle limit) :=
  ⟨1, le_refl 1, by simp [run, h]⟩

lemma Reaches.to_cap {prog w oracle cap s₁ bound s₂}
    (h : Reaches prog w oracle cap s₁ bound s₂) (hb : bound ≤ cap) (hhalt : prog[s₂.pc]? = none) :
    run prog w oracle cap cap s₁ = s₂ := by
  rcases h with ⟨t, ht, hr⟩
  have hle : t ≤ cap := le_trans ht hb
  have hcap : t + (cap - t) = cap := by omega
  calc run prog w oracle cap cap s₁
      = run prog w oracle cap (t + (cap - t)) s₁ := by rw [hcap]
    _ = run prog w oracle cap (cap - t) (run prog w oracle cap t s₁) := run_add ..
    _ = run prog w oracle cap (cap - t) s₂ := by rw [hr]
    _ = s₂ := run_halted prog w oracle cap hhalt (cap - t)

def shiftInstr (off : ℕ) : Instruction → Instruction
  | .branchN a b yes no => .branchN a b (yes + off) (no + off)
  | .branchR a b yes no => .branchR a b (yes + off) (no + off)
  | c => c

lemma shiftInstr_zero (c : Instruction) : shiftInstr 0 c = c := by
  cases c <;> simp [shiftInstr]

lemma shiftInstr_add (a b : ℕ) (c : Instruction) :
    shiftInstr a (shiftInstr b c) = shiftInstr (a + b) c := by
  cases c <;> simp [shiftInstr] <;> omega

def shiftProg (off : ℕ) (b : List Instruction) : List Instruction :=
  b.map (shiftInstr off)

@[simp] lemma shiftProg_length (off : ℕ) (b : List Instruction) :
    (shiftProg off b).length = b.length := by
  simp [shiftProg]

lemma shiftProg_zero (b : List Instruction) : shiftProg 0 b = b := by
  induction b with
  | nil => rfl
  | cons c cs ih =>
    unfold shiftProg at ih ⊢
    simp [shiftInstr_zero, ih]

lemma shiftProg_add (a b : ℕ) (p : List Instruction) :
    shiftProg a (shiftProg b p) = shiftProg (a + b) p := by
  simp [shiftProg, List.map_map, Function.comp_def, shiftInstr_add]

def Contains (prog : List Instruction) (off : ℕ) (b : List Instruction) : Prop :=
  ∀ i (hi : i < b.length), prog[off + i]? = some (shiftInstr off b[i])

lemma Contains.self (b : List Instruction) : Contains b 0 b := by
  intro i hi
  simp [shiftInstr_zero, hi]

lemma Contains.at {prog off b} (h : Contains prog off b) (i : ℕ) (hi : i < b.length) :
    prog[off + i]? = some (shiftInstr off b[i]) :=
  h i hi

lemma Contains.of_getElem? {prog off b} (h : Contains prog off b) {i : ℕ} {c : Instruction}
    (hc : b[i]? = some c) : prog[off + i]? = some (shiftInstr off c) := by
  have hi : i < b.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc
    cases hc
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hc
  subst hc
  exact h i hi

lemma Contains.of_append_left {prog off b₁ b₂} (h : Contains prog off (b₁ ++ b₂)) :
    Contains prog off b₁ := by
  intro i hi
  have hc : (b₁ ++ b₂)[i]? = some b₁[i] := by
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  exact h.of_getElem? hc

lemma Contains.of_append_right {prog off b₁ b₂}
    (h : Contains prog off (b₁ ++ shiftProg b₁.length b₂)) :
    Contains prog (off + b₁.length) b₂ := by
  intro i hi
  have hc : (b₁ ++ shiftProg b₁.length b₂)[b₁.length + i]? = some (shiftInstr b₁.length b₂[i]) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

def seq (b₁ b₂ : List Instruction) : List Instruction :=
  b₁ ++ shiftProg b₁.length b₂

@[simp] lemma seq_length (b₁ b₂ : List Instruction) :
    (seq b₁ b₂).length = b₁.length + b₂.length := by
  simp [seq]

lemma Contains.seq_left {prog off b₁ b₂} (h : Contains prog off (seq b₁ b₂)) :
    Contains prog off b₁ :=
  h.of_append_left

lemma Contains.seq_right {prog off b₁ b₂} (h : Contains prog off (seq b₁ b₂)) :
    Contains prog (off + b₁.length) b₂ :=
  h.of_append_right

def ifLeN (a b : ℕ) (thenB elseB : List Instruction) : List Instruction :=
  [.branchN a b 1 (thenB.length + 2)] ++
    shiftProg 1 thenB ++
    [.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2)] ++
    shiftProg (thenB.length + 2) elseB

@[simp] lemma ifLeN_length (a b : ℕ) (thenB elseB : List Instruction) :
    (ifLeN a b thenB elseB).length = thenB.length + elseB.length + 2 := by
  simp [ifLeN]; omega

lemma Contains.ifLeN_head {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    prog[off]? = some (.branchN a b (1 + off) (thenB.length + 2 + off)) := by
  have h0 := h.of_getElem? (i := 0) (c := .branchN a b 1 (thenB.length + 2)) (by simp [ifLeN])
  simpa [shiftInstr] using h0

lemma Contains.ifLeN_then {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    Contains prog (off + 1) thenB := by
  intro i hi
  have hc : (ifLeN a b thenB elseB)[1 + i]? = some (shiftInstr 1 thenB[i]) := by
    simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append]
    rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [hi])]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

lemma Contains.ifLeN_jump {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    prog[off + 1 + thenB.length]? =
      some (.branchN 0 0 (thenB.length + elseB.length + 2 + off)
        (thenB.length + elseB.length + 2 + off)) := by
  have hc : (ifLeN a b thenB elseB)[1 + thenB.length]? =
      some (.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2)) := by
    simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append]
    rw [show 1 + thenB.length = thenB.length + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp)]
    simp
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc] at h1
  simpa [shiftInstr] using h1

lemma Contains.ifLeN_else {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    Contains prog (off + (thenB.length + 2)) elseB := by
  intro i hi
  have hc : (ifLeN a b thenB elseB)[(thenB.length + 2) + i]? =
      some (shiftInstr (thenB.length + 2) elseB[i]) := by
    simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append]
    rw [show thenB.length + 2 + i = (thenB.length + 1 + i) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp; omega)]
    simp only [shiftProg_length]
    rw [show thenB.length + 1 + i - thenB.length = i + 1 by omega, List.getElem?_cons_succ]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

lemma reaches_ifLeN_true {prog off a b thenB elseB w oracle limit s s' bound}
    (hc : Contains prog off (ifLeN a b thenB elseB))
    (hpc : s.pc = off) (hcond : s.natReg a ≤ s.natReg b)
    (hthen : Reaches prog w oracle limit {s with pc := off + 1} bound s')
    (hs'pc : s'.pc = off + 1 + thenB.length) :
    Reaches prog w oracle limit s (bound + 2) {s' with pc := off + (ifLeN a b thenB elseB).length} := by
  have h1 : Reaches prog w oracle limit s 1 {s with pc := off + 1} := by
    have hstep := Reaches.step (w := w) (oracle := oracle) (limit := limit)
      (by rw [hpc]; exact hc.ifLeN_head)
    simpa [advance, hcond, Nat.add_comm] using hstep
  have h2 : Reaches prog w oracle limit s' 1
      {s' with pc := off + (ifLeN a b thenB elseB).length} := by
    have hstep := Reaches.step (w := w) (oracle := oracle) (limit := limit)
      (by rw [hs'pc]; exact hc.ifLeN_jump)
    simpa [advance, ifLeN_length, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep
  exact ((h1.trans hthen).trans h2).mono (by omega)

lemma reaches_ifLeN_false {prog off a b thenB elseB w oracle limit s s' bound}
    (hc : Contains prog off (ifLeN a b thenB elseB))
    (hpc : s.pc = off) (hcond : ¬ (s.natReg a ≤ s.natReg b))
    (helse : Reaches prog w oracle limit {s with pc := off + (thenB.length + 2)} bound s') :
    Reaches prog w oracle limit s (bound + 1) s' := by
  have h1 : Reaches prog w oracle limit s 1 {s with pc := off + (thenB.length + 2)} := by
    have hstep := Reaches.step (w := w) (oracle := oracle) (limit := limit)
      (by rw [hpc]; exact hc.ifLeN_head)
    simpa [advance, hcond, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep
  exact (h1.trans helse).mono (by omega)

def whileLeN (a b : ℕ) (body : List Instruction) : List Instruction :=
  [.branchN a b 1 (body.length + 2)] ++
    shiftProg 1 body ++
    [.branchN 0 0 0 0]

@[simp] lemma whileLeN_length (a b : ℕ) (body : List Instruction) :
    (whileLeN a b body).length = body.length + 2 := by
  simp [whileLeN]

lemma Contains.whileLeN_head {prog off a b body}
    (h : Contains prog off (whileLeN a b body)) :
    prog[off]? = some (.branchN a b (1 + off) (body.length + 2 + off)) := by
  have h0 := h.of_getElem? (i := 0) (c := .branchN a b 1 (body.length + 2)) (by simp [whileLeN])
  simpa [shiftInstr] using h0

lemma Contains.whileLeN_body {prog off a b body}
    (h : Contains prog off (whileLeN a b body)) :
    Contains prog (off + 1) body := by
  intro i hi
  have hc : (whileLeN a b body)[1 + i]? = some (shiftInstr 1 body[i]) := by
    simp only [whileLeN, List.cons_append, List.nil_append]
    rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [hi])]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

lemma Contains.whileLeN_back {prog off a b body}
    (h : Contains prog off (whileLeN a b body)) :
    prog[off + 1 + body.length]? = some (.branchN 0 0 off off) := by
  have hc : (whileLeN a b body)[1 + body.length]? = some (.branchN 0 0 0 0) := by
    simp only [whileLeN, List.cons_append, List.nil_append]
    rw [show 1 + body.length = body.length + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp)]
    simp
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc] at h1
  simpa [shiftInstr] using h1

lemma reaches_whileLeN {prog off a b body w oracle limit}
    (hc : Contains prog off (whileLeN a b body))
    (Inv : ℕ → Registers → Prop) (stepBound : ℕ)
    (hstop : ∀ s, Inv 0 s → ¬ (s.natReg a ≤ s.natReg b))
    (hstep : ∀ k s, Inv (k + 1) s → s.pc = off →
      s.natReg a ≤ s.natReg b ∧
      ∃ s', Reaches prog w oracle limit {s with pc := off + 1} stepBound s' ∧
        s'.pc = off + 1 + body.length ∧ Inv k {s' with pc := off}) :
    ∀ k s, Inv k s → s.pc = off →
      ∃ s_end, Reaches prog w oracle limit s (k * (stepBound + 2) + 1) s_end ∧
        s_end.pc = off + (whileLeN a b body).length ∧ Inv 0 {s_end with pc := off} := by
  intro k
  induction k with
  | zero =>
    intro s hinv hpc
    have hcond := hstop s hinv
    have h1 : Reaches prog w oracle limit s 1 {s with pc := off + (whileLeN a b body).length} := by
      have hs := Reaches.step (w := w) (oracle := oracle) (limit := limit)
        (by rw [hpc]; exact hc.whileLeN_head)
      simpa [advance, hcond, whileLeN_length, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs
    refine ⟨{s with pc := off + (whileLeN a b body).length}, h1.mono (by omega), rfl, ?_⟩
    have heq : {s with pc := off} = s := by cases s; simp at hpc; subst hpc; rfl
    simpa [heq] using hinv
  | succ k ih =>
    intro s hinv hpc
    obtain ⟨hcond, s', hbody, hs'pc, hinv'⟩ := hstep k s hinv hpc
    have h1 : Reaches prog w oracle limit s 1 {s with pc := off + 1} := by
      have hs := Reaches.step (w := w) (oracle := oracle) (limit := limit)
        (by rw [hpc]; exact hc.whileLeN_head)
      simpa [advance, hcond, Nat.add_comm] using hs
    have hback : Reaches prog w oracle limit s' 1 {s' with pc := off} := by
      have hs := Reaches.step (w := w) (oracle := oracle) (limit := limit)
        (by rw [hs'pc]; exact hc.whileLeN_back)
      simpa [advance] using hs
    obtain ⟨s_end, hrest, hpc_end, hinv_end⟩ := ih {s' with pc := off} hinv' rfl
    refine ⟨s_end, (((h1.trans hbody).trans hback).trans hrest).mono ?_, hpc_end, hinv_end⟩
    ring_nf; omega

/-! ### Section 3: Straight-line Execution, `ifEqN`, Register Map, and `recoverProg` -/

def isStraightInstr : Instruction → Bool
  | .branchN _ _ _ _ => false
  | .branchR _ _ _ _ => false
  | _ => true

lemma shiftInstr_of_straight {off : ℕ} {c : Instruction} (hc : isStraightInstr c = true) :
    shiftInstr off c = c := by
  cases c <;> simp [isStraightInstr, shiftInstr] at hc ⊢

lemma advance_pc_of_straight {c : Instruction} (hc : isStraightInstr c = true)
    (s : Registers) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    (advance c s w oracle limit).pc = s.pc + 1 := by
  cases c <;> simp [isStraightInstr, advance] at hc ⊢

noncomputable def execStraight (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    List Instruction → Registers → Registers
  | [], s => s
  | c :: cs, s => execStraight w oracle limit cs (advance c s w oracle limit)

lemma execStraight_pc {w oracle limit} :
    ∀ (b : List Instruction), (∀ c ∈ b, isStraightInstr c = true) →
      ∀ s : Registers, (execStraight w oracle limit b s).pc = s.pc + b.length
  | [], _, s => by simp [execStraight]
  | c :: cs, hb, s => by
    simp only [execStraight, List.length_cons]
    rw [execStraight_pc cs (fun x hx => hb x (by simp [hx])),
      advance_pc_of_straight (hb c (by simp))]
    omega

lemma reaches_straight {prog off w oracle limit} :
    ∀ (b : List Instruction) (s : Registers),
      Contains prog off b →
      (∀ c ∈ b, isStraightInstr c = true) →
      s.pc = off →
      Reaches prog w oracle limit s b.length (execStraight w oracle limit b s)
  | [], s, _, _, _ => by simpa [execStraight] using Reaches.refl
  | c :: cs, s, hc, hst, hpc => by
    have h0 : prog[s.pc]? = some c := by
      have hget := hc.of_getElem? (i := 0) (c := c) rfl
      rw [Nat.add_zero, shiftInstr_of_straight (hst c (by simp))] at hget
      rw [hpc]; exact hget
    have hstep : Reaches prog w oracle limit s 1 (advance c s w oracle limit) := Reaches.step h0
    have htail : Contains prog (off + 1) cs := by
      intro i hi
      have hget := hc.of_getElem? (i := i + 1) (c := cs[i]) (by simp [hi])
      have hidx : off + (i + 1) = off + 1 + i := by omega
      rw [hidx] at hget
      rw [hget]
      congr 1
      rw [shiftInstr_of_straight (hst cs[i] (by simp)),
          shiftInstr_of_straight (hst cs[i] (by simp))]
    have hrec := reaches_straight (off := off + 1) (w := w) (oracle := oracle) (limit := limit)
      cs (advance c s w oracle limit)
      htail (fun x hx => hst x (by simp [hx]))
      (by rw [advance_pc_of_straight (hst c (by simp)), hpc])
    simpa [execStraight, List.length_cons, Nat.add_comm] using hstep.trans hrec

lemma execStraight_with_pc {w oracle limit} :
    ∀ (b : List Instruction), (∀ c ∈ b, isStraightInstr c = true) →
      ∀ (s : Registers) (p₁ p₂ : ℕ),
        {execStraight w oracle limit b {s with pc := p₁} with pc := p₂} =
          {execStraight w oracle limit b s with pc := p₂}
  | [], _, s, _, _ => rfl
  | c :: cs, hb, s, p₁, p₂ => by
    have hadv : advance c {s with pc := p₁} w oracle limit =
        {advance c s w oracle limit with pc := p₁ + 1} := by
      cases c <;> simp [isStraightInstr, advance] at hb ⊢
    simp only [execStraight, hadv]
    exact execStraight_with_pc cs (fun x hx => hb x (by simp [hx]))
      (advance c s w oracle limit) (p₁ + 1) p₂

def ifEqN (a b : ℕ) (thenB elseB : List Instruction) : List Instruction :=
  ifLeN a b (ifLeN b a thenB elseB) elseB

@[simp] lemma ifEqN_length (a b : ℕ) (thenB elseB : List Instruction) :
    (ifEqN a b thenB elseB).length = thenB.length + 2 * elseB.length + 4 := by
  simp [ifEqN]; omega

lemma reaches_ifEqN_straight {prog off a b thenB elseB w oracle limit s}
    (hc : Contains prog off (ifEqN a b thenB elseB))
    (hthenS : ∀ c ∈ thenB, isStraightInstr c = true)
    (helseS : ∀ c ∈ elseB, isStraightInstr c = true)
    (hpc : s.pc = off) :
    Reaches prog w oracle limit s (max thenB.length elseB.length + 4)
      { (if s.natReg a = s.natReg b then execStraight w oracle limit thenB s
         else execStraight w oracle limit elseB s) with
        pc := off + (ifEqN a b thenB elseB).length } := by
  unfold ifEqN at hc ⊢
  by_cases hab : s.natReg a = s.natReg b
  · simp only [hab, ite_true]
    have h1 : s.natReg a ≤ s.natReg b := by omega
    have h2 : s.natReg b ≤ s.natReg a := by omega
    have hinner_c := hc.ifLeN_then
    have hthen_exec := reaches_straight (w := w) (oracle := oracle) (limit := limit)
      thenB {s with pc := off + 1 + 1} hinner_c.ifLeN_then hthenS rfl
    have hthen_pc : (execStraight w oracle limit thenB {s with pc := off + 1 + 1}).pc =
        off + 1 + 1 + thenB.length := execStraight_pc thenB hthenS _
    have hinner := reaches_ifLeN_true (s := {s with pc := off + 1}) hinner_c rfl h2 hthen_exec hthen_pc
    have houter := reaches_ifLeN_true hc hpc h1 hinner (by simp)
    have heq : {execStraight w oracle limit thenB {s with pc := off + 1 + 1} with
        pc := off + (ifLeN a b (ifLeN b a thenB elseB) elseB).length} =
        {execStraight w oracle limit thenB s with
        pc := off + (ifLeN a b (ifLeN b a thenB elseB) elseB).length} :=
      execStraight_with_pc thenB hthenS s (off + 1 + 1) _
    rw [heq] at houter
    exact houter.mono (by omega)
  · simp only [hab, ite_false]
    by_cases h1 : s.natReg a ≤ s.natReg b
    · have h2 : ¬ (s.natReg b ≤ s.natReg a) := by omega
      have hinner_c := hc.ifLeN_then
      have helse_exec := reaches_straight (w := w) (oracle := oracle) (limit := limit)
        elseB {s with pc := off + 1 + (thenB.length + 2)} hinner_c.ifLeN_else helseS rfl
      have helse_pc : (execStraight w oracle limit elseB {s with pc := off + 1 + (thenB.length + 2)}).pc =
          off + 1 + (ifLeN b a thenB elseB).length := by
        rw [execStraight_pc elseB helseS]; simp; omega
      have hinner := reaches_ifLeN_false (s := {s with pc := off + 1}) hinner_c rfl h2 helse_exec
      have houter := reaches_ifLeN_true hc hpc h1 hinner helse_pc
      have heq : {execStraight w oracle limit elseB {s with pc := off + 1 + (thenB.length + 2)} with
          pc := off + (ifLeN a b (ifLeN b a thenB elseB) elseB).length} =
          {execStraight w oracle limit elseB s with
          pc := off + (ifLeN a b (ifLeN b a thenB elseB) elseB).length} :=
        execStraight_with_pc elseB helseS s (off + 1 + (thenB.length + 2)) _
      rw [heq] at houter
      exact houter.mono (by omega)
    · have helse_exec := reaches_straight (w := w) (oracle := oracle) (limit := limit)
        elseB {s with pc := off + ((ifLeN b a thenB elseB).length + 2)} hc.ifLeN_else helseS rfl
      have houter := reaches_ifLeN_false hc hpc h1 helse_exec
      have helse_pc : (execStraight w oracle limit elseB
          {s with pc := off + ((ifLeN b a thenB elseB).length + 2)}).pc =
          off + (ifLeN a b (ifLeN b a thenB elseB) elseB).length := by
        rw [execStraight_pc elseB helseS]; simp; omega
      have heq : execStraight w oracle limit elseB
          {s with pc := off + ((ifLeN b a thenB elseB).length + 2)} =
          {execStraight w oracle limit elseB s with
            pc := off + (ifLeN a b (ifLeN b a thenB elseB) elseB).length} := by
        have hpc_eq := execStraight_with_pc (w := w) (oracle := oracle) (limit := limit)
          elseB helseS s
          (off + ((ifLeN b a thenB elseB).length + 2))
          (off + (ifLeN a b (ifLeN b a thenB elseB) elseB).length)
        rw [← hpc_eq]
        cases h : execStraight w oracle limit elseB
          {s with pc := off + ((ifLeN b a thenB elseB).length + 2)}
        simp only [h] at helse_pc
        simp [helse_pc]
      rw [heq] at houter
      exact houter.mono (by omega)

-- Natural register indices (0..23; arrays live at OUT_BASE = n+64 and ACT_BASE = 2*n+64)
abbrev N_N : ℕ := 0
abbrev N_ONE : ℕ := 1
abbrev N_ZERO : ℕ := 2
abbrev N_TWO : ℕ := 3
abbrev N_THREE : ℕ := 4
abbrev N_OUT_BASE : ℕ := 5
abbrev N_ACT_BASE : ℕ := 6
abbrev N_M : ℕ := 7
abbrev N_OUT_IDX : ℕ := 8
abbrev N_ACURR : ℕ := 9
abbrev N_B : ℕ := 10
abbrev N_I : ℕ := 11
abbrev N_J : ℕ := 12
abbrev N_P : ℕ := 13
abbrev N_Q : ℕ := 14
abbrev N_U : ℕ := 15
abbrev N_V : ℕ := 16
abbrev N_ADDR1 : ℕ := 17
abbrev N_ADDR2 : ℕ := 18
abbrev N_TMP1 : ℕ := 19
abbrev N_TMP2 : ℕ := 20
abbrev N_LIM : ℕ := 21
abbrev N_DEL : ℕ := 22
abbrev N_ANEXT : ℕ := 23

-- Real register indices (0..10)
abbrev R_W : ℕ := 0
abbrev R_M_REAL : ℕ := 1
abbrev R_BIGM : ℕ := 2
abbrev R_VAL : ℕ := 3
abbrev R_ONE : ℕ := 4
abbrev R_SIX : ℕ := 5
abbrev R_THREE : ℕ := 6
abbrev R_TMP1 : ℕ := 7
abbrev R_TMP2 : ℕ := 8
abbrev R_TMP3 : ℕ := 9
abbrev R_TMP4 : ℕ := 10

def wEff (isTour : Bool) (w : ℕ → ℕ → ℝ) (u v : ℕ) : ℝ :=
  if isTour then shifted w (fun x => -w 0 x) u v else w u v

lemma wEff_symm (isTour : Bool) (w : ℕ → ℕ → ℝ) (hsym : ∀ x y, w x y = w y x) (u v : ℕ) :
    wEff isTour w u v = wEff isTour w v u := by
  cases isTour <;> simp only [wEff, shifted, Bool.false_eq_true, ite_false, ite_true]
  · exact hsym u v
  · rw [hsym u v]; ring

lemma abs_wEff_le (isTour : Bool) (w : ℕ → ℕ → ℝ) (W : ℝ)
    (hbound : ∀ x y, |w x y| ≤ W) (u v : ℕ) :
    |wEff isTour w u v| ≤ (if isTour then 3 * W else W) := by
  cases isTour
  · simpa [wEff] using hbound u v
  · simp only [wEff, shifted, ite_true]
    have h1 := hbound u v
    have h2 := hbound 0 u
    have h3 := hbound 0 v
    have htri1 := abs_add_le (w u v + -w 0 u) (-w 0 v)
    have htri2 := abs_add_le (w u v) (-w 0 u)
    rw [abs_neg] at htri1 htri2
    linarith

def evalWeight (isTour : Bool) (outReg iReg jReg : ℕ) : List Instruction :=
  if isTour then
    [ .readWeight outReg iReg jReg,
      .readWeight R_TMP1 N_ZERO iReg,
      .rminus outReg outReg R_TMP1,
      .readWeight R_TMP1 N_ZERO jReg,
      .rminus outReg outReg R_TMP1 ]
  else
    [ .readWeight outReg iReg jReg ]

def initConstProg : List Instruction :=
  [ .nset N_ONE 1,
    .nset N_ZERO 0,
    .nset N_TWO 2,
    .nset N_THREE 3,
    .nset N_TMP1 64,
    .nplus N_OUT_BASE N_N N_TMP1,
    .nplus N_ACT_BASE N_OUT_BASE N_N,
    .rconst R_ONE 1,
    .rconst R_SIX 6,
    .rconst R_THREE 3,
    .rconst R_W 0 ]

def computeWInnerBody : List Instruction :=
  [ .readWeight R_TMP1 N_I N_J,
    .rtimes R_TMP1 R_TMP1 R_TMP1,
    .rplus R_TMP1 R_TMP1 R_ONE,
    .rplus R_W R_W R_TMP1,
    .nplus N_J N_J N_ONE ]

def computeWOuterBody : List Instruction :=
  seq [.nset N_J 0]
    (seq (whileLeN N_J N_LIM computeWInnerBody)
      [.nplus N_I N_I N_ONE])

def computeWProg : List Instruction :=
  seq [.nminus N_LIM N_N N_ONE, .nset N_I 0]
    (whileLeN N_I N_LIM computeWOuterBody)

def initASetup (isTour : Bool) : List Instruction :=
  if isTour then
    [ .nstore N_OUT_BASE N_ZERO,
      .nset N_OUT_IDX 1,
      .nminus N_M N_N N_ONE,
      .nset N_TMP1 1,
      .rconst R_M_REAL 0,
      .nminus N_LIM N_M N_ONE,
      .nset N_I 0 ]
  else
    [ .nset N_OUT_IDX 0,
      .nplus N_M N_N N_ZERO,
      .nset N_TMP1 0,
      .rconst R_M_REAL 0,
      .nminus N_LIM N_M N_ONE,
      .nset N_I 0 ]

def initABody : List Instruction :=
  [ .nplus N_ADDR1 N_ACT_BASE N_I,
    .nplus N_TMP2 N_TMP1 N_I,
    .nstore N_ADDR1 N_TMP2,
    .rplus R_M_REAL R_M_REAL R_ONE,
    .nplus N_I N_I N_ONE ]

def initAProg (isTour : Bool) : List Instruction :=
  seq (initASetup isTour) (whileLeN N_I N_LIM initABody)

def initQueryInnerBody (isTour : Bool) : List Instruction :=
  [.nplus N_ADDR2 N_ACT_BASE N_J, .nload N_V N_ADDR2] ++
    evalWeight isTour R_VAL N_U N_V ++
    [.queryEntry N_I N_J R_VAL, .nplus N_J N_J N_ONE]

def initQueryOuterBody (isTour : Bool) : List Instruction :=
  seq [.nplus N_ADDR1 N_ACT_BASE N_I, .nload N_U N_ADDR1, .nset N_J 0]
    (seq (whileLeN N_J N_LIM (initQueryInnerBody isTour))
      [.nplus N_I N_I N_ONE])

def initQueryPost : List Instruction :=
  [ .ask N_M N_P N_Q,
    .nplus N_ADDR1 N_ACT_BASE N_P,
    .nload N_ACURR N_ADDR1,
    .nplus N_ADDR2 N_ACT_BASE N_Q,
    .nload N_B N_ADDR2,
    .nplus N_ADDR1 N_OUT_BASE N_OUT_IDX,
    .nstore N_ADDR1 N_ACURR,
    .nplus N_OUT_IDX N_OUT_IDX N_ONE,
    .nminus N_M N_M N_ONE,
    .rminus R_M_REAL R_M_REAL R_ONE,
    .nplus N_ADDR2 N_ACT_BASE N_M,
    .nload N_TMP1 N_ADDR2,
    .nplus N_ADDR1 N_ACT_BASE N_P,
    .nstore N_ADDR1 N_TMP1 ]

def initQueryProg (isTour : Bool) : List Instruction :=
  seq [.nminus N_LIM N_M N_ONE, .nset N_I 0]
    (seq (whileLeN N_I N_LIM (initQueryOuterBody isTour))
      initQueryPost)

def mainQueryInnerBody (isTour : Bool) : List Instruction :=
  seq ( [.nplus N_ADDR2 N_ACT_BASE N_J, .nload N_V N_ADDR2] ++
        evalWeight isTour R_VAL N_U N_V ++
        evalWeight isTour R_TMP3 N_ACURR N_V ++
        [.rminus R_VAL R_VAL R_TMP2, .rminus R_VAL R_VAL R_TMP3] )
    (seq (ifEqN N_U N_B [.rplus R_VAL R_VAL R_BIGM] [])
      (seq (ifEqN N_V N_B [.rplus R_VAL R_VAL R_BIGM] [])
        [.queryEntry N_I N_J R_VAL, .nplus N_J N_J N_ONE]))

def mainQueryOuterBody (isTour : Bool) : List Instruction :=
  seq ( [.nplus N_ADDR1 N_ACT_BASE N_I, .nload N_U N_ADDR1] ++
        evalWeight isTour R_TMP2 N_ACURR N_U ++
        [.nset N_J 0] )
    (seq (whileLeN N_J N_LIM (mainQueryInnerBody isTour))
      [.nplus N_I N_I N_ONE])

def mainLoopSetup : List Instruction :=
  [ .rtimes R_TMP4 R_SIX R_M_REAL,
    .rplus R_TMP4 R_TMP4 R_ONE,
    .rplus R_BIGM R_W R_ONE,
    .rtimes R_BIGM R_TMP4 R_BIGM,
    .nminus N_LIM N_M N_ONE,
    .nset N_I 0 ]

def mainLoopAskAndLoad : List Instruction :=
  [ .ask N_M N_P N_Q,
    .nplus N_ADDR1 N_ACT_BASE N_P,
    .nload N_U N_ADDR1,
    .nplus N_ADDR2 N_ACT_BASE N_Q,
    .nload N_V N_ADDR2 ]

def mainLoopUpdate : List Instruction :=
  [ .nplus N_ADDR1 N_OUT_BASE N_OUT_IDX,
    .nstore N_ADDR1 N_ANEXT,
    .nplus N_OUT_IDX N_OUT_IDX N_ONE,
    .nplus N_ACURR N_ANEXT N_ZERO,
    .nminus N_M N_M N_ONE,
    .rminus R_M_REAL R_M_REAL R_ONE,
    .nplus N_ADDR2 N_ACT_BASE N_M,
    .nload N_TMP1 N_ADDR2,
    .nplus N_ADDR1 N_ACT_BASE N_DEL,
    .nstore N_ADDR1 N_TMP1 ]

def mainLoopBody (isTour : Bool) : List Instruction :=
  seq mainLoopSetup
    (seq (whileLeN N_I N_LIM (mainQueryOuterBody isTour))
      (seq mainLoopAskAndLoad
        (seq (ifEqN N_U N_B
                [.nplus N_ANEXT N_V N_ZERO, .nplus N_DEL N_Q N_ZERO]
                [.nplus N_ANEXT N_U N_ZERO, .nplus N_DEL N_P N_ZERO])
          mainLoopUpdate)))

def mainLoopProg (isTour : Bool) : List Instruction :=
  whileLeN N_THREE N_M (mainLoopBody isTour)

def finishTwoProg : List Instruction :=
  seq [.nload N_U N_ACT_BASE, .nplus N_ADDR1 N_ACT_BASE N_ONE, .nload N_V N_ADDR1]
    (seq (ifEqN N_U N_B [.nplus N_ANEXT N_V N_ZERO] [.nplus N_ANEXT N_U N_ZERO])
      [ .nplus N_ADDR1 N_OUT_BASE N_OUT_IDX,
        .nstore N_ADDR1 N_ANEXT,
        .nplus N_OUT_IDX N_OUT_IDX N_ONE,
        .nplus N_ADDR1 N_OUT_BASE N_OUT_IDX,
        .nstore N_ADDR1 N_B ])

def corePathProg (isTour : Bool) : List Instruction :=
  seq (initAProg isTour)
    (seq (initQueryProg isTour)
      (seq (mainLoopProg isTour) finishTwoProg))

def tourThreeProg : List Instruction :=
  [ .nstore N_OUT_BASE N_ZERO,
    .nplus N_ADDR1 N_OUT_BASE N_ONE,
    .nstore N_ADDR1 N_ONE,
    .nplus N_ADDR1 N_OUT_BASE N_TWO,
    .nstore N_ADDR1 N_TWO ]

def finalCopyPhaseABody : List Instruction :=
  [ .nplus 4 0 2,
    .nload 5 4,
    .nstore 2 5,
    .nplus 2 2 1 ]

def finalCopyPhaseB : List Instruction :=
  [ .nset 2 5, .nplus 5 0 2, .nload 5 5,
    .nset 2 4, .nplus 4 0 2, .nload 4 4,
    .nset 2 3, .nplus 3 0 2, .nload 3 3,
    .nset 2 2, .nplus 2 0 2, .nload 2 2,
    .nplus 1 0 1, .nload 1 1,
    .nload 0 0 ]

def finalCopyProg : List Instruction :=
  seq [.nminus 3 0 1, .nplus 0 5 2, .nset 2 6]
    (seq (whileLeN 2 3 finalCopyPhaseABody) finalCopyPhaseB)

def recoverProg (isTour : Bool) : List Instruction :=
  seq initConstProg
    (seq computeWProg
      (seq (if isTour then
              ifLeN N_N N_THREE tourThreeProg
                (seq [.rtimes R_W R_W R_THREE] (corePathProg true))
            else corePathProg false)
        finalCopyProg))

/-! ### Section 4: Block-by-Block Hoare Correctness Proofs -/

structure BaseEnv (n : ℕ) (s : Registers) : Prop where
  hN : s.natReg N_N = n
  hOne : s.natReg N_ONE = 1
  hZero : s.natReg N_ZERO = 0
  hTwo : s.natReg N_TWO = 2
  hThree : s.natReg N_THREE = 3
  hOutBase : s.natReg N_OUT_BASE = n + 64
  hActBase : s.natReg N_ACT_BASE = 2 * n + 64
  hROne : s.realReg R_ONE = 1
  hRSix : s.realReg R_SIX = 6
  hRThree : s.realReg R_THREE = 3

lemma BaseEnv.of_with_pc {n s p} (h : BaseEnv n {s with pc := p}) : BaseEnv n s :=
  ⟨h.hN, h.hOne, h.hZero, h.hTwo, h.hThree, h.hOutBase, h.hActBase, h.hROne, h.hRSix, h.hRThree⟩

lemma execStraight_append {w oracle limit} :
    ∀ (a b : List Instruction) (s : Registers),
      execStraight w oracle limit (a ++ b) s =
        execStraight w oracle limit b (execStraight w oracle limit a s)
  | [], _, _ => rfl
  | _ :: as, b, _ => execStraight_append as b _

def readSlice (nr : ℕ → ℕ) (base len : ℕ) : List ℕ :=
  (List.range len).map (fun i => nr (base + i))

@[simp] lemma readSlice_length (nr : ℕ → ℕ) (base len : ℕ) :
    (readSlice nr base len).length = len := by
  simp [readSlice]

lemma readSlice_getD (nr : ℕ → ℕ) (base len i : ℕ) (hi : i < len) :
    (readSlice nr base len).getD i 0 = nr (base + i) := by
  simp [readSlice, List.getD_eq_getElem?_getD, hi]

lemma readSlice_eq_of_eq {nr₁ nr₂ : ℕ → ℕ} {base len : ℕ}
    (h : ∀ i < len, nr₁ (base + i) = nr₂ (base + i)) :
    readSlice nr₁ base len = readSlice nr₂ base len := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [readSlice, List.getElem_map, List.getElem_range]
    exact h i (by simpa using hi1)

lemma readSlice_append_one (nr : ℕ → ℕ) (base len : ℕ) :
    readSlice nr base (len + 1) = readSlice nr base len ++ [nr (base + len)] := by
  simp [readSlice, List.range_succ]

lemma readSlice_update_outside (nr : ℕ → ℕ) (base len addr v : ℕ)
    (h : ∀ i < len, addr ≠ base + i) :
    readSlice (Function.update nr addr v) base len = readSlice nr base len := by
  apply readSlice_eq_of_eq
  intro i hi
  exact Function.update_of_ne (h i hi).symm v nr

lemma readSlice_swap_delete (nr : ℕ → ℕ) (base m p : ℕ) :
    readSlice (Function.update nr (base + p) (nr (base + m))) base m =
      ((readSlice nr base (m + 1)).set p ((readSlice nr base (m + 1)).getD m 0)).take m := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have him : i < m := by simpa using hi1
    simp only [readSlice, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_set, List.getD_eq_getElem?_getD]
    have hm1 : m < m + 1 := Nat.lt_succ_self m
    simp only [List.getElem?_map, List.getElem?_range hm1, Option.map_some, Option.getD_some]
    by_cases hpi : p = i
    · subst hpi
      simp [Function.update]
    · have hne : base + i ≠ base + p := by omega
      rw [Function.update_of_ne hne, if_neg hpi]

lemma evalWeight_straight (isTour : Bool) (outReg iReg jReg : ℕ) :
    ∀ c ∈ evalWeight isTour outReg iReg jReg, isStraightInstr c = true := by
  cases isTour <;> intro c hc <;>
    simp [evalWeight] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

lemma execStraight_evalWeight (isTour : Bool) (outReg iReg jReg : ℕ)
    (hout : outReg ≠ R_TMP1) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) (s : Registers)
    (hzero : s.natReg N_ZERO = 0) :
    let s' := execStraight w oracle limit (evalWeight isTour outReg iReg jReg) s
    s'.natReg = s.natReg ∧
    s'.query = s.query ∧
    s'.realReg outReg = wEff isTour (undirected w) (s.natReg iReg) (s.natReg jReg) ∧
    (∀ r, r ≠ outReg → r ≠ R_TMP1 → s'.realReg r = s.realReg r) := by
  cases isTour
  · simp only [evalWeight, execStraight, advance, wEff, Bool.false_eq_true, ite_false]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · simp [Function.update]
    · intro r hr _
      exact Function.update_of_ne hr _ _
  · simp only [evalWeight, execStraight, advance, wEff, shifted, ite_true]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hout, hzero]
      ring
    · intro r hr1 hr2
      simp only [Function.update_of_ne hr1, Function.update_of_ne hr2]

lemma spec_initConst {prog off n w oracle limit}
    (hc : Contains prog off initConstProg) (s : Registers)
    (hpc : s.pc = off) (hN : s.natReg N_N = n) :
    ∃ s', Reaches prog w oracle limit s initConstProg.length s' ∧
      s'.pc = off + initConstProg.length ∧ BaseEnv n s' ∧ s'.realReg R_W = 0 := by
  have hst : ∀ c ∈ initConstProg, isStraightInstr c = true := by
    intro c h; simp [initConstProg] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨execStraight w oracle limit initConstProg s,
    reaches_straight initConstProg s hc hst hpc,
    by rw [execStraight_pc initConstProg hst, hpc], ?_, ?_⟩
  · constructor <;>
      (simp [initConstProg, execStraight, advance, Function.update, hN]; try omega)
  · simp [initConstProg, execStraight, advance, Function.update]

lemma spec_computeW {prog off n w oracle limit}
    (hc : Contains prog off computeWProg) (hn : 3 ≤ n) (s : Registers)
    (hpc : s.pc = off) (henv : BaseEnv n s) (hW0 : s.realReg R_W = 0) :
    ∃ s', Reaches prog w oracle limit s (8 * n * n + 8 * n + 8) s' ∧
      s'.pc = off + computeWProg.length ∧
      BaseEnv n s' ∧
      0 ≤ s'.realReg R_W ∧
      (∀ i < n, ∀ j < n, |undirected w i j| ≤ s'.realReg R_W) ∧
      (∀ a ≥ 64, s'.natReg a = s.natReg a) := by
  let setup : List Instruction := [.nminus N_LIM N_N N_ONE, .nset N_I 0]
  have hst_setup : ∀ c ∈ setup, isStraightInstr c = true := by
    intro c h; simp [setup] at h; rcases h with rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit setup s
  have hr1 : Reaches prog w oracle limit s 2 s1 :=
    reaches_straight setup s hc.seq_left hst_setup hpc
  have hs1pc : s1.pc = off + 2 := by rw [execStraight_pc setup hst_setup, hpc]; rfl
  have hc_outer : Contains prog (off + 2) (whileLeN N_I N_LIM computeWOuterBody) := hc.seq_right
  let OuterInv (k : ℕ) (st : Registers) : Prop :=
    k ≤ n ∧
    BaseEnv n st ∧
    st.natReg N_LIM = n - 1 ∧
    st.natReg N_I = n - k ∧
    0 ≤ st.realReg R_W ∧
    (∀ i < n - k, ∀ j < n, |undirected w i j| ≤ st.realReg R_W) ∧
    (∀ a ≥ 64, st.natReg a = s.natReg a)
  have hinv_init : OuterInv n s1 := by
    refine ⟨le_refl n, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> simp [s1, setup, execStraight, advance, Function.update,
        henv.hN, henv.hOne, henv.hZero, henv.hTwo, henv.hThree,
        henv.hOutBase, henv.hActBase, henv.hROne, henv.hRSix, henv.hRThree]
    · simp [s1, setup, execStraight, advance, Function.update, henv.hN, henv.hOne]
    · simp [s1, setup, execStraight, advance, Function.update]
    · simp [s1, setup, execStraight, advance, hW0]
    · intro i hi; omega
    · intro a ha
      have hne1 : a ≠ N_I := by dsimp [N_I]; omega
      have hne2 : a ≠ N_LIM := by dsimp [N_LIM]; omega
      simp [s1, setup, execStraight, advance, Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hinner_st : ∀ c ∈ computeWInnerBody, isStraightInstr c = true := by
    intro c h; simp [computeWInnerBody] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  have houter := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_outer
    OuterInv (7 * n + 4)
    (fun st h => by
      rcases h with ⟨_, _, hlim, hi, _, _, _⟩
      rw [hi, hlim]; omega)
    (fun k st hinv _ => by
      rcases hinv with ⟨hk, hbe, hlim, hi, hWge, hbound, hhi⟩
      have hcond : st.natReg N_I ≤ st.natReg N_LIM := by rw [hi, hlim]; omega
      refine ⟨hcond, ?_⟩
      have hc_ob := hc_outer.whileLeN_body
      let setJ : List Instruction := [.nset N_J 0]
      have hst_setJ : ∀ c ∈ setJ, isStraightInstr c = true := by
        intro c h; simp [setJ] at h; subst h; rfl
      let st1 := execStraight w oracle limit setJ {st with pc := off + 2 + 1}
      have hr_setJ : Reaches prog w oracle limit {st with pc := off + 2 + 1} 1 st1 :=
        reaches_straight setJ {st with pc := off + 2 + 1} hc_ob.seq_left hst_setJ rfl
      have hst1pc : st1.pc = off + 2 + 1 + 1 := by
        rw [execStraight_pc setJ hst_setJ]; rfl
      have hc_in := hc_ob.seq_right.seq_left
      let InnerInv (jrem : ℕ) (st' : Registers) : Prop :=
        jrem ≤ n ∧
        BaseEnv n st' ∧
        st'.natReg N_LIM = n - 1 ∧
        st'.natReg N_I = n - (k + 1) ∧
        st'.natReg N_J = n - jrem ∧
        0 ≤ st'.realReg R_W ∧
        (∀ i < n - (k + 1), ∀ j < n, |undirected w i j| ≤ st'.realReg R_W) ∧
        (∀ j < n - jrem, |undirected w (n - (k + 1)) j| ≤ st'.realReg R_W) ∧
        (∀ a ≥ 64, st'.natReg a = s.natReg a)
      have hinner_init : InnerInv n st1 := by
        refine ⟨le_refl n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor <;> simp [st1, setJ, execStraight, advance, Function.update,
            hbe.hN, hbe.hOne, hbe.hZero, hbe.hTwo, hbe.hThree,
            hbe.hOutBase, hbe.hActBase, hbe.hROne, hbe.hRSix, hbe.hRThree]
        · simp [st1, setJ, execStraight, advance, Function.update, hlim]
        · simp [st1, setJ, execStraight, advance, Function.update, hi]
        · simp [st1, setJ, execStraight, advance, Function.update]
        · simpa [st1, setJ, execStraight, advance] using hWge
        · simpa [st1, setJ, execStraight, advance] using hbound
        · intro j hj; omega
        · intro a ha
          have hne : a ≠ N_J := by dsimp [N_J]; omega
          simp only [st1, setJ, execStraight, advance, Function.update_of_ne hne]
          exact hhi a ha
      have hinner := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_in
        InnerInv 5
        (fun st' h => by rcases h with ⟨_, _, hl, _, hj, _, _, _, _⟩; rw [hj, hl]; omega)
        (fun jrem st' hinv' _ => by
          rcases hinv' with ⟨hjrem, hbe', hlim', hi', hj', hWge', hb1', hb2', hhi'⟩
          refine ⟨by rw [hj', hlim']; omega, ?_⟩
          let st2 := execStraight w oracle limit computeWInnerBody {st' with pc := off + 2 + 1 + 1 + 1}
          have hr_ib : Reaches prog w oracle limit {st' with pc := off + 2 + 1 + 1 + 1} 5 st2 :=
            reaches_straight computeWInnerBody _ hc_in.whileLeN_body hinner_st rfl
          have hW_step : st2.realReg R_W =
              st'.realReg R_W + (undirected w (n - (k + 1)) (n - (jrem + 1)) *
                undirected w (n - (k + 1)) (n - (jrem + 1)) + 1) := by
            simp [st2, computeWInnerBody, execStraight, advance, Function.update,
              hi', hj', hbe'.hROne]
          have hval_nonneg : 0 ≤ undirected w (n - (k + 1)) (n - (jrem + 1)) *
              undirected w (n - (k + 1)) (n - (jrem + 1)) + 1 := by
            have := mul_self_nonneg (undirected w (n - (k + 1)) (n - (jrem + 1)))
            linarith
          have hval_abs : |undirected w (n - (k + 1)) (n - (jrem + 1))| ≤
              undirected w (n - (k + 1)) (n - (jrem + 1)) *
                undirected w (n - (k + 1)) (n - (jrem + 1)) + 1 := by
            have := abs_le_sq_add_one (undirected w (n - (k + 1)) (n - (jrem + 1)))
            rwa [sq] at this
          refine ⟨st2, hr_ib, by rw [execStraight_pc computeWInnerBody hinner_st]; rfl, ?_⟩
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · constructor <;> simp [st2, computeWInnerBody, execStraight, advance, Function.update,
              hbe'.hN, hbe'.hOne, hbe'.hZero, hbe'.hTwo, hbe'.hThree,
              hbe'.hOutBase, hbe'.hActBase, hbe'.hROne, hbe'.hRSix, hbe'.hRThree]
          · simp [st2, computeWInnerBody, execStraight, advance, Function.update, hlim']
          · simp [st2, computeWInnerBody, execStraight, advance, Function.update, hi']
          · simp [st2, computeWInnerBody, execStraight, advance, Function.update, hj', hbe'.hOne]
            omega
          · linarith
          · intro i hi_lt j hj_lt
            have := hb1' i hi_lt j hj_lt
            linarith
          · intro j hj_lt
            by_cases hj_eq : j = n - (jrem + 1)
            · subst hj_eq; linarith
            · have := hb2' j (by omega)
              linarith
          · intro a ha
            have hne : a ≠ N_J := by dsimp [N_J]; omega
            simp only [st2, computeWInnerBody, execStraight, advance, Function.update_of_ne hne]
            exact hhi' a ha)
        n st1 hinner_init hst1pc
      obtain ⟨st_in, hr_in, hpc_in, hinv_in⟩ := hinner
      rcases hinv_in with ⟨_, hbe_in, hlim_in, hi_in, _, hWge_in, hb1_in, hb2_in, hhi_in⟩
      dsimp only at hlim_in hi_in hWge_in hb1_in hb2_in hhi_in
      have hbe_in' : BaseEnv n st_in := hbe_in.of_with_pc
      let incI : List Instruction := [.nplus N_I N_I N_ONE]
      have hst_incI : ∀ c ∈ incI, isStraightInstr c = true := by
        intro c h; simp [incI] at h; subst h; rfl
      have hc_incI : Contains prog (off + 2 + 1 + 1 + (whileLeN N_J N_LIM computeWInnerBody).length) incI := by
        simpa [Nat.add_assoc] using hc_ob.seq_right.seq_right
      let st_end := execStraight w oracle limit incI st_in
      have hr_incI : Reaches prog w oracle limit st_in 1 st_end :=
        reaches_straight incI st_in hc_incI hst_incI (by simpa [Nat.add_assoc] using hpc_in)
      refine ⟨st_end, ((hr_setJ.trans hr_in).trans hr_incI).mono (by omega), ?_, ?_⟩
      · rw [execStraight_pc incI hst_incI, hpc_in]
        simp [computeWOuterBody, incI]; omega
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor <;> simp [st_end, incI, execStraight, advance, Function.update,
            hbe_in'.hN, hbe_in'.hOne, hbe_in'.hZero, hbe_in'.hTwo, hbe_in'.hThree,
            hbe_in'.hOutBase, hbe_in'.hActBase, hbe_in'.hROne, hbe_in'.hRSix, hbe_in'.hRThree]
        · simp [st_end, incI, execStraight, advance, Function.update, hlim_in]
        · simp [st_end, incI, execStraight, advance, Function.update, hi_in, hbe_in'.hOne]; omega
        · simpa [st_end, incI, execStraight, advance] using hWge_in
        · intro i hi_lt j hj_lt
          simp only [st_end, incI, execStraight, advance]
          by_cases heq : i = n - (k + 1)
          · subst heq; exact hb2_in j (by omega)
          · exact hb1_in i (by omega) j hj_lt
        · intro a ha
          have hne : a ≠ N_I := by dsimp [N_I]; omega
          simp only [st_end, incI, execStraight, advance, Function.update_of_ne hne]
          exact hhi_in a ha)
    n s1 hinv_init hs1pc
  obtain ⟨s_end, hr_out, hpc_out, hinv_out⟩ := houter
  rcases hinv_out with ⟨_, hbe_out, _, _, hWge_out, hbound_out, hhi_out⟩
  dsimp only at hWge_out hbound_out hhi_out
  refine ⟨s_end, (hr1.trans hr_out).mono ?_, ?_, hbe_out.of_with_pc, hWge_out, ?_, hhi_out⟩
  · nlinarith
  · rw [hpc_out]; simp [computeWProg, Nat.add_assoc]
  · intro i hi j hj; exact hbound_out i (by omega) j hj

lemma spec_finalCopy {prog off n w oracle limit}
    (hc : Contains prog off finalCopyProg) (hn : 3 ≤ n) (s : Registers)
    (hpc : s.pc = off) (henv : BaseEnv n s) :
    ∃ s', Reaches prog w oracle limit s (7 * n + 25) s' ∧
      s'.pc = off + finalCopyProg.length ∧
      ∀ i < n, s'.natReg i = s.natReg (n + 64 + i) := by
  let setup : List Instruction := [.nminus 3 0 1, .nplus 0 5 2, .nset 2 6]
  have hst_setup : ∀ c ∈ setup, isStraightInstr c = true := by
    intro c h; simp [setup] at h; rcases h with rfl | rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit setup s
  have hr1 : Reaches prog w oracle limit s 3 s1 :=
    reaches_straight setup s hc.seq_left hst_setup hpc
  have hs1pc : s1.pc = off + 3 := by rw [execStraight_pc setup hst_setup, hpc]; rfl
  have hc_loop := hc.seq_right.seq_left
  let k0 := n - 6
  let Inv (k : ℕ) (st : Registers) : Prop :=
    k ≤ k0 ∧
    st.natReg 0 = n + 64 ∧
    st.natReg 1 = 1 ∧
    st.natReg 2 = max 6 n - k ∧
    st.natReg 3 = n - 1 ∧
    (∀ i, 6 ≤ i → i < max 6 n - k → st.natReg i = s.natReg (n + 64 + i)) ∧
    (∀ i < n, st.natReg (n + 64 + i) = s.natReg (n + 64 + i))
  have hinv0 : Inv k0 s1 := by
    refine ⟨le_refl k0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s1, setup, execStraight, advance, Function.update, henv.hOutBase, henv.hZero]
    · simp [s1, setup, execStraight, advance, Function.update, henv.hOne]
    · simp [s1, setup, execStraight, advance, Function.update, k0]; omega
    · simp [s1, setup, execStraight, advance, Function.update, henv.hN, henv.hOne]
    · intro i hi1 hi2; simp [k0] at hi2; omega
    · intro i hi
      simp only [s1, setup, execStraight, advance, Function.update]
      split_ifs <;> omega
  have hst_body : ∀ c ∈ finalCopyPhaseABody, isStraightInstr c = true := by
    intro c h; simp [finalCopyPhaseABody] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  have hloop := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_loop
    Inv 4
    (fun st h => by rcases h with ⟨_, _, _, h2, h3, _, _⟩; rw [h2, h3]; omega)
    (fun k st hinv _ => by
      rcases hinv with ⟨hk, h0, h1, h2, h3, hcopied, hout⟩
      have hidx_val : max 6 n - (k + 1) = n - (k + 1) := by dsimp [k0] at hk; omega
      have hi_ge : 6 ≤ n - (k + 1) := by dsimp [k0] at hk; omega
      have hi_lt : n - (k + 1) < n := by dsimp [k0] at hk; omega
      have h2' : st.natReg 2 = n - (k + 1) := by omega
      refine ⟨by rw [h2', h3]; omega, ?_⟩
      let st_a := advance (.nplus 4 0 2) {st with pc := off + 3 + 1} w oracle limit
      have h_a_nr : st_a.natReg = Function.update st.natReg 4 (n + 64 + (n - (k + 1))) := by
        simp [st_a, advance, h0, h2']
      let st_b := advance (.nload 5 4) st_a w oracle limit
      have h_b_nr : st_b.natReg = Function.update st_a.natReg 5 (s.natReg (n + 64 + (n - (k + 1)))) := by
        have h4ne : n + 64 + (n - (k + 1)) ≠ 4 := by omega
        simp [st_b, advance, h_a_nr, Function.update_self, Function.update_of_ne h4ne,
          hout (n - (k + 1)) hi_lt]
      let st_c := advance (.nstore 2 5) st_b w oracle limit
      have h_c_nr : st_c.natReg =
          Function.update st_b.natReg (n - (k + 1)) (s.natReg (n + 64 + (n - (k + 1)))) := by
        simp [st_c, advance, h_b_nr, h_a_nr, Function.update_self, h2']
      let st2 := execStraight w oracle limit finalCopyPhaseABody {st with pc := off + 3 + 1}
      have hst2_eq : st2 = advance (.nplus 2 2 1) st_c w oracle limit := rfl
      have h_2_nr : st2.natReg = Function.update st_c.natReg 2 (n - k) := by
        have h2ne : (2 : ℕ) ≠ n - (k + 1) := by omega
        have h1ne : (1 : ℕ) ≠ n - (k + 1) := by omega
        rw [hst2_eq]
        simp only [advance, h_c_nr, h_b_nr, h_a_nr,
          Function.update_of_ne h2ne, Function.update_of_ne h1ne,
          Function.update_of_ne (show (2 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (2 : ℕ) ≠ 4 by decide),
          Function.update_of_ne (show (1 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (1 : ℕ) ≠ 4 by decide),
          h2', h1]
        congr 1; omega
      have hr_b : Reaches prog w oracle limit {st with pc := off + 3 + 1} 4 st2 :=
        reaches_straight finalCopyPhaseABody _ hc_loop.whileLeN_body hst_body rfl
      refine ⟨st2, hr_b, by rw [execStraight_pc finalCopyPhaseABody hst_body]; rfl, ?_⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        simp [Function.update_of_ne (show (0 : ℕ) ≠ n - (k + 1) by omega), h0]
      · rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        simp [Function.update_of_ne (show (1 : ℕ) ≠ n - (k + 1) by omega), h1]
      · rw [h_2_nr, Function.update_self]; dsimp [k0] at hk; omega
      · rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        simp [Function.update_of_ne (show (3 : ℕ) ≠ n - (k + 1) by omega), h3]
      · intro i hi1 hi2
        rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        rw [Function.update_of_ne (by omega)]
        by_cases heq : i = n - (k + 1)
        · subst heq; simp
        · rw [Function.update_of_ne heq, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hcopied i hi1 (by dsimp [k0] at hk; omega)
      · intro i hi
        rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hout i hi)
    k0 s1 hinv0 hs1pc
  obtain ⟨s2, hr_loop, hs2pc, hinv2⟩ := hloop
  rcases hinv2 with ⟨_, h0, h1, _, _, hcopied, hout⟩
  dsimp only at h0 h1 hcopied hout
  have hc_B : Contains prog (off + 3 + (whileLeN 2 3 finalCopyPhaseABody).length) finalCopyPhaseB := by
    simpa [Nat.add_assoc] using hc.seq_right.seq_right
  have hst_B : ∀ c ∈ finalCopyPhaseB, isStraightInstr c = true := by
    intro c h; simp [finalCopyPhaseB] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> rfl
  let s3 := execStraight w oracle limit finalCopyPhaseB s2
  have hr_B : Reaches prog w oracle limit s2 finalCopyPhaseB.length s3 :=
    reaches_straight finalCopyPhaseB s2 hc_B hst_B (by simpa [Nat.add_assoc] using hs2pc)
  -- Step finalCopyPhaseB cleanly in 6 small pieces to keep terms tiny
  have hload_slot : ∀ (k : ℕ) (st : Registers), 2 ≤ k → k ≤ 5 →
      st.natReg 0 = n + 64 →
      (execStraight w oracle limit [.nset 2 k, .nplus k 0 2, .nload k k] st).natReg =
        Function.update (Function.update st.natReg 2 k) k (st.natReg (n + 64 + k)) := by
    intro k st hk1 hk2 hst0
    have h0ne2 : (0 : ℕ) ≠ 2 := by decide
    have h0nek : (0 : ℕ) ≠ k := by omega
    have hmemne : n + 64 + k ≠ k := by omega
    have hmemne2 : n + 64 + k ≠ 2 := by omega
    funext x
    simp only [execStraight, advance, Function.update_self, Function.update_of_ne h0ne2, hst0]
    by_cases hxk : x = k
    · subst hxk
      simp only [Function.update_self, Function.update_of_ne hmemne, Function.update_of_ne hmemne2]
    · rw [Function.update_of_ne hxk, Function.update_of_ne hxk, Function.update_of_ne hxk]
  let t5 := execStraight w oracle limit [.nset 2 5, .nplus 5 0 2, .nload 5 5] s2
  have ht5 : t5.natReg = Function.update (Function.update s2.natReg 2 5) 5 (s2.natReg (n + 64 + 5)) :=
    hload_slot 5 s2 (by omega) (by omega) h0
  let t4 := execStraight w oracle limit [.nset 2 4, .nplus 4 0 2, .nload 4 4] t5
  have ht4 : t4.natReg = Function.update (Function.update t5.natReg 2 4) 4 (t5.natReg (n + 64 + 4)) :=
    hload_slot 4 t5 (by omega) (by omega) (by rw [ht5]; simp [h0])
  let t3 := execStraight w oracle limit [.nset 2 3, .nplus 3 0 2, .nload 3 3] t4
  have ht3 : t3.natReg = Function.update (Function.update t4.natReg 2 3) 3 (t4.natReg (n + 64 + 3)) :=
    hload_slot 3 t4 (by omega) (by omega) (by rw [ht4, ht5]; simp [h0])
  let t2 := execStraight w oracle limit [.nset 2 2, .nplus 2 0 2, .nload 2 2] t3
  have ht2 : t2.natReg = Function.update (Function.update t3.natReg 2 2) 2 (t3.natReg (n + 64 + 2)) :=
    hload_slot 2 t3 (by omega) (by omega) (by rw [ht3, ht4, ht5]; simp [h0])
  let t1 := execStraight w oracle limit [.nplus 1 0 1, .nload 1 1] t2
  have ht1 : t1.natReg = Function.update t2.natReg 1 (t2.natReg (n + 64 + 1)) := by
    have ht2_0 : t2.natReg 0 = n + 64 := by rw [ht2, ht3, ht4, ht5]; simp [h0]
    have ht2_1 : t2.natReg 1 = 1 := by rw [ht2, ht3, ht4, ht5]; simp [h1]
    have hmem1 : n + 64 + 1 ≠ 1 := by omega
    funext x
    simp only [t1, execStraight, advance, ht2_0, ht2_1]
    by_cases hx1 : x = 1
    · subst hx1; simp [Function.update_self]
    · rw [Function.update_of_ne hx1, Function.update_of_ne hx1, Function.update_of_ne hx1]
  have hs3_eq : s3 = execStraight w oracle limit [.nload 0 0] t1 := rfl
  have ht0 : s3.natReg = Function.update t1.natReg 0 (t1.natReg (n + 64)) := by
    have ht1_0 : t1.natReg 0 = n + 64 := by rw [ht1, ht2, ht3, ht4, ht5]; simp [h0]
    rw [hs3_eq]
    simp [execStraight, advance, ht1_0]
  refine ⟨s3, ((hr1.trans hr_loop).trans hr_B).mono ?_, ?_, ?_⟩
  · simp [finalCopyPhaseB, k0]; omega
  · rw [execStraight_pc finalCopyPhaseB hst_B, hs2pc]
    simp [finalCopyProg, Nat.add_assoc]
  · intro i hi
    by_cases h6 : 6 ≤ i
    · rw [ht0, ht1, ht2, ht3, ht4, ht5]
      repeat rw [Function.update_of_ne (by omega)]
      exact hcopied i h6 (by omega)
    · have h05 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases h05 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ht0, Function.update_self, ht1, ht2, ht3, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        simpa using hout 0 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_self, ht2, ht3, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 1 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_self, ht3, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 2 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht3, Function.update_self, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 3 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht3, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht4, Function.update_self, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 4 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht3, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht4, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht5, Function.update_self]
        exact hout 5 (by omega)

def startOut (isTour : Bool) : ℕ := if isTour then 1 else 0
def uLen (isTour : Bool) (n : ℕ) : ℕ := if isTour then n - 1 else n
def uVerts (isTour : Bool) (n : ℕ) : List ℕ :=
  if isTour then (List.range (n - 1)).map (· + 1) else List.range n

@[simp] lemma uVerts_length (isTour : Bool) (n : ℕ) :
    (uVerts isTour n).length = uLen isTour n := by
  cases isTour <;> simp [uVerts, uLen]

lemma uVerts_nodup (isTour : Bool) (n : ℕ) : (uVerts isTour n).Nodup := by
  cases isTour
  · simpa [uVerts] using List.nodup_range
  · simp only [uVerts, ite_true]
    exact List.nodup_range.map (fun _ _ h => by omega)

lemma uVerts_eq_range_map (isTour : Bool) (n : ℕ) :
    uVerts isTour n = (List.range (uLen isTour n)).map (fun i => startOut isTour + i) := by
  cases isTour
  · simp [uVerts, uLen, startOut]
  · simp [uVerts, uLen, startOut, Nat.add_comm]

lemma spec_initA {prog off isTour n w oracle limit W_eff}
    (hc : Contains prog off (initAProg isTour))
    (hU : 3 ≤ uLen isTour n) (s : Registers)
    (hpc : s.pc = off) (henv : BaseEnv n s) (hW : s.realReg R_W = W_eff) :
    ∃ s', Reaches prog w oracle limit s (8 * n + 15) s' ∧
      s'.pc = off + (initAProg isTour).length ∧
      BaseEnv n s' ∧
      s'.realReg R_W = W_eff ∧
      s'.natReg N_M = uLen isTour n ∧
      s'.realReg R_M_REAL = (uLen isTour n : ℝ) ∧
      s'.natReg N_OUT_IDX = startOut isTour ∧
      (isTour = true → s'.natReg (n + 64) = 0) ∧
      readSlice s'.natReg (2 * n + 64) (uLen isTour n) = uVerts isTour n := by
  have hst_setup : ∀ c ∈ initASetup isTour, isStraightInstr c = true := by
    cases isTour <;> intro c h <;> simp [initASetup] at h <;>
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit (initASetup isTour) s
  have hr1 : Reaches prog w oracle limit s (initASetup isTour).length s1 :=
    reaches_straight (initASetup isTour) s hc.seq_left hst_setup hpc
  have hs1pc : s1.pc = off + (initASetup isTour).length := by
    rw [execStraight_pc (initASetup isTour) hst_setup, hpc]
  have hs1_props : BaseEnv n s1 ∧ s1.realReg R_W = W_eff ∧
      s1.natReg N_M = uLen isTour n ∧ s1.natReg N_TMP1 = startOut isTour ∧
      s1.natReg N_OUT_IDX = startOut isTour ∧ s1.natReg N_LIM = uLen isTour n - 1 ∧
      s1.natReg N_I = 0 ∧ s1.realReg R_M_REAL = 0 ∧
      (isTour = true → s1.natReg (n + 64) = 0) := by
    cases isTour
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
      · constructor <;> simp [s1, initASetup, execStraight, advance, Function.update,
          henv.hN, henv.hOne, henv.hZero, henv.hTwo, henv.hThree,
          henv.hOutBase, henv.hActBase, henv.hROne, henv.hRSix, henv.hRThree]
      · simp [s1, initASetup, execStraight, advance, Function.update, hW]
      · simp [s1, initASetup, execStraight, advance, Function.update, henv.hN, henv.hZero, uLen]
      · simp [s1, initASetup, execStraight, advance, Function.update, startOut]
      · simp [s1, initASetup, execStraight, advance, Function.update, startOut]
      · simp [s1, initASetup, execStraight, advance, Function.update, henv.hN, henv.hZero, henv.hOne, uLen]
      · simp [s1, initASetup, execStraight, advance, Function.update]
      · simp [s1, initASetup, execStraight, advance, Function.update]
    · have h64 : ∀ r < 64, r ≠ n + 64 := fun r hr => by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor <;> simp [s1, initASetup, execStraight, advance, Function.update,
          henv.hN, henv.hOne, henv.hZero, henv.hTwo, henv.hThree,
          henv.hOutBase, henv.hActBase, henv.hROne, henv.hRSix, henv.hRThree,
          h64 0 (by decide), h64 1 (by decide), h64 2 (by decide), h64 3 (by decide),
          h64 4 (by decide), h64 5 (by decide), h64 6 (by decide)]
      · simp [s1, initASetup, execStraight, advance, Function.update, hW]
      · simp [s1, initASetup, execStraight, advance, Function.update, henv.hN, henv.hOne,
          henv.hOutBase, uLen, h64 0 (by decide), h64 1 (by decide)]
      · simp [s1, initASetup, execStraight, advance, Function.update, startOut]
      · simp [s1, initASetup, execStraight, advance, Function.update, startOut]
      · simp [s1, initASetup, execStraight, advance, Function.update, henv.hN, henv.hOne,
          henv.hOutBase, uLen, h64 0 (by decide), h64 1 (by decide)]
      · simp [s1, initASetup, execStraight, advance, Function.update]
      · simp [s1, initASetup, execStraight, advance, Function.update]
      · intro _
        simp [s1, initASetup, execStraight, advance, Function.update, henv.hOutBase, henv.hZero,
          (h64 11 (by decide)).symm, (h64 21 (by decide)).symm, (h64 19 (by decide)).symm,
          (h64 7 (by decide)).symm, (h64 8 (by decide)).symm]
  have hc_loop := hc.seq_right
  let Ulen := uLen isTour n
  let Inv (k : ℕ) (st : Registers) : Prop :=
    k ≤ Ulen ∧
    BaseEnv n st ∧
    st.realReg R_W = W_eff ∧
    st.natReg N_M = Ulen ∧
    st.natReg N_TMP1 = startOut isTour ∧
    st.natReg N_OUT_IDX = startOut isTour ∧
    st.natReg N_LIM = Ulen - 1 ∧
    st.natReg N_I = Ulen - k ∧
    st.realReg R_M_REAL = ((Ulen - k : ℕ) : ℝ) ∧
    (isTour = true → st.natReg (n + 64) = 0) ∧
    (∀ i < Ulen - k, st.natReg (2 * n + 64 + i) = startOut isTour + i)
  have hinv0 : Inv Ulen s1 := by
    rcases hs1_props with ⟨hbe, hW', hM, hT1, hOI, hLim, hI, hMR, h0⟩
    refine ⟨le_refl Ulen, hbe, hW', hM, hT1, hOI, hLim, by rw [hI]; omega,
      by simp [hMR], h0, fun i hi => by omega⟩
  have hst_body : ∀ c ∈ initABody, isStraightInstr c = true := by
    intro c h; simp [initABody] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hloop := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_loop
    Inv 5
    (fun st h => by rcases h with ⟨_, _, _, _, _, _, hlim, hi, _, _, _⟩; rw [hi, hlim]; omega)
    (fun k st hinv _ => by
      rcases hinv with ⟨hk, hbe, hW', hM, hT1, hOI, hLim, hI, hMR, h0, hA⟩
      have hU_le_n : Ulen ≤ n := by cases isTour <;> dsimp [Ulen, uLen] <;> omega
      have hi_lt : Ulen - (k + 1) < Ulen := by omega
      refine ⟨by rw [hI, hLim]; omega, ?_⟩
      let st_a := advance (.nplus N_ADDR1 N_ACT_BASE N_I)
        {st with pc := off + (initASetup isTour).length + 1} w oracle limit
      have ha_nr : st_a.natReg = Function.update st.natReg N_ADDR1 (2 * n + 64 + (Ulen - (k + 1))) := by
        simp [st_a, advance, hbe.hActBase, hI]
      let st_b := advance (.nplus N_TMP2 N_TMP1 N_I) st_a w oracle limit
      have hb_nr : st_b.natReg = Function.update st_a.natReg N_TMP2 (startOut isTour + (Ulen - (k + 1))) := by
        simp [st_b, advance, ha_nr, hT1, hI]
      let st_c := advance (.nstore N_ADDR1 N_TMP2) st_b w oracle limit
      have hc_nr : st_c.natReg =
          Function.update st_b.natReg (2 * n + 64 + (Ulen - (k + 1))) (startOut isTour + (Ulen - (k + 1))) := by
        simp [st_c, advance, hb_nr, ha_nr]
      let st_d := advance (.rplus R_M_REAL R_M_REAL R_ONE) st_c w oracle limit
      have hd_nr : st_d.natReg = st_c.natReg := rfl
      have hd_rr : st_d.realReg = Function.update st.realReg R_M_REAL (((Ulen - k : ℕ) : ℝ)) := by
        have hcast : ((Ulen - (k + 1) : ℕ) : ℝ) + 1 = ((Ulen - k : ℕ) : ℝ) := by
          have : Ulen - (k + 1) + 1 = Ulen - k := by omega
          rw [← this]; push_cast; ring
        simp [st_d, st_c, st_b, st_a, advance, hMR, hbe.hROne, hcast]
      let st2 := execStraight w oracle limit initABody {st with pc := off + (initASetup isTour).length + 1}
      have hst2_eq : st2 = advance (.nplus N_I N_I N_ONE) st_d w oracle limit := rfl
      have h2_nr : st2.natReg = Function.update st_c.natReg N_I (Ulen - k) := by
        have hne1 : N_I ≠ 2 * n + 64 + (Ulen - (k + 1)) := by dsimp [N_I]; omega
        have hne2 : N_ONE ≠ 2 * n + 64 + (Ulen - (k + 1)) := by dsimp [N_ONE]; omega
        rw [hst2_eq]
        simp only [advance, hd_nr, hc_nr, hb_nr, ha_nr,
          Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne (show N_I ≠ N_TMP2 by decide),
          Function.update_of_ne (show N_I ≠ N_ADDR1 by decide),
          Function.update_of_ne (show N_ONE ≠ N_TMP2 by decide),
          Function.update_of_ne (show N_ONE ≠ N_ADDR1 by decide),
          hI, hbe.hOne]
        congr 1; omega
      have h2_rr : st2.realReg = Function.update st.realReg R_M_REAL (((Ulen - k : ℕ) : ℝ)) := by
        rw [hst2_eq]; exact hd_rr
      have hpres : ∀ r < 64, r ≠ N_I → r ≠ N_TMP2 → r ≠ N_ADDR1 → st2.natReg r = st.natReg r := by
        intro r hr h1 h2 h3
        rw [h2_nr, hc_nr, hb_nr, ha_nr]
        rw [Function.update_of_ne h1, Function.update_of_ne (by omega),
            Function.update_of_ne h2, Function.update_of_ne h3]
      have hr_b : Reaches prog w oracle limit {st with pc := off + (initASetup isTour).length + 1} 5 st2 :=
        reaches_straight initABody _ hc_loop.whileLeN_body hst_body rfl
      refine ⟨st2, hr_b, execStraight_pc initABody hst_body _, ?_⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · rw [hpres N_N (by decide) (by decide) (by decide) (by decide)]; exact hbe.hN
        · rw [hpres N_ONE (by decide) (by decide) (by decide) (by decide)]; exact hbe.hOne
        · rw [hpres N_ZERO (by decide) (by decide) (by decide) (by decide)]; exact hbe.hZero
        · rw [hpres N_TWO (by decide) (by decide) (by decide) (by decide)]; exact hbe.hTwo
        · rw [hpres N_THREE (by decide) (by decide) (by decide) (by decide)]; exact hbe.hThree
        · rw [hpres N_OUT_BASE (by decide) (by decide) (by decide) (by decide)]; exact hbe.hOutBase
        · rw [hpres N_ACT_BASE (by decide) (by decide) (by decide) (by decide)]; exact hbe.hActBase
        · rw [h2_rr, Function.update_of_ne (by decide)]; exact hbe.hROne
        · rw [h2_rr, Function.update_of_ne (by decide)]; exact hbe.hRSix
        · rw [h2_rr, Function.update_of_ne (by decide)]; exact hbe.hRThree
      · rw [h2_rr, Function.update_of_ne (by decide)]; exact hW'
      · rw [hpres N_M (by decide) (by decide) (by decide) (by decide)]; exact hM
      · rw [hpres N_TMP1 (by decide) (by decide) (by decide) (by decide)]; exact hT1
      · rw [hpres N_OUT_IDX (by decide) (by decide) (by decide) (by decide)]; exact hOI
      · rw [hpres N_LIM (by decide) (by decide) (by decide) (by decide)]; exact hLim
      · rw [h2_nr, Function.update_self]
      · rw [h2_rr, Function.update_self]
      · intro ht
        rw [h2_nr, hc_nr, hb_nr, ha_nr]
        have hne1 : n + 64 ≠ N_I := by dsimp [N_I]; omega
        have hne2 : n + 64 ≠ 2 * n + 64 + (Ulen - (k + 1)) := by omega
        have hne3 : n + 64 ≠ N_TMP2 := by dsimp [N_TMP2]; omega
        have hne4 : n + 64 ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne hne3, Function.update_of_ne hne4]
        exact h0 ht
      · intro i hi
        rw [h2_nr, hc_nr, hb_nr, ha_nr]
        have hne1 : 2 * n + 64 + i ≠ N_I := by dsimp [N_I]; omega
        rw [Function.update_of_ne hne1]
        by_cases heq : i = Ulen - (k + 1)
        · subst heq; simp
        · have hne2 : 2 * n + 64 + i ≠ 2 * n + 64 + (Ulen - (k + 1)) := by omega
          have hne3 : 2 * n + 64 + i ≠ N_TMP2 := by dsimp [N_TMP2]; omega
          have hne4 : 2 * n + 64 + i ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
          rw [Function.update_of_ne hne2, Function.update_of_ne hne3, Function.update_of_ne hne4]
          exact hA i (by omega))
    Ulen s1 hinv0 hs1pc
  obtain ⟨s_end, hr_loop, hpc_end, hinv_end⟩ := hloop
  rcases hinv_end with ⟨_, hbe, hW', hM, _, hOI, _, _, hMR, h0, hA⟩
  dsimp only at hW' hM hOI hMR h0 hA
  refine ⟨s_end, (hr1.trans hr_loop).mono ?_, ?_, hbe.of_with_pc, hW', hM,
    by simpa using hMR, hOI, h0, ?_⟩
  · cases isTour <;> simp [initASetup, Ulen, uLen] <;> omega
  · rw [hpc_end]; simp [initAProg, Nat.add_assoc]
  · rw [uVerts_eq_range_map]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < Ulen := by simpa [Ulen] using hi1
      simp only [readSlice, List.getElem_map, List.getElem_range]
      exact hA i (by omega)

def MainInv (isTour : Bool) (n : ℕ) (w : ℕ → ℕ → ℝ) (W_eff : ℝ) (k : ℕ) (s : Registers) : Prop :=
  let Ulen := uLen isTour n
  let w_eff := wEff isTour (undirected w)
  let m := k + 2
  let pLen := Ulen - m
  m ≤ Ulen - 1 ∧
  BaseEnv n s ∧
  s.realReg R_W = W_eff ∧
  (isTour = true → s.natReg (n + 64) = 0) ∧
  s.natReg N_M = m ∧
  s.realReg R_M_REAL = (m : ℝ) ∧
  s.natReg N_OUT_IDX = startOut isTour + pLen ∧
  let P := readSlice s.natReg (n + 64 + startOut isTour) pLen
  let A := readSlice s.natReg (2 * n + 64) m
  P.getLast? = some (s.natReg N_ACURR) ∧
  (P ++ A).Perm (uVerts isTour n) ∧
  s.natReg N_B ∈ A ∧
  ∃ q₀ : Route ℕ, q₀.vertices.Perm A ∧ q₀.finish = s.natReg N_B ∧
    ∀ t : List ℕ, t.Perm (uVerts isTour n) → pathCost w_eff (P ++ q₀.vertices) ≤ pathCost w_eff t

lemma spec_initQuery {prog off isTour n w oracle limit W_eff}
    (hc : Contains prog off (initQueryProg isTour))
    (horacle : validEndpoints oracle)
    (hU : 3 ≤ uLen isTour n) (hlim : uLen isTour n ≤ limit)
    (s : Registers) (hpc : s.pc = off)
    (henv : BaseEnv n s) (hW : s.realReg R_W = W_eff)
    (hM : s.natReg N_M = uLen isTour n) (hMR : s.realReg R_M_REAL = (uLen isTour n : ℝ))
    (hOI : s.natReg N_OUT_IDX = startOut isTour)
    (h0 : isTour = true → s.natReg (n + 64) = 0)
    (hA : readSlice s.natReg (2 * n + 64) (uLen isTour n) = uVerts isTour n) :
    ∃ s', Reaches prog w oracle limit s (12 * n * n + 10 * n + 30) s' ∧
      s'.pc = off + (initQueryProg isTour).length ∧
      MainInv isTour n w W_eff (uLen isTour n - 3) s' := by
  let Ulen := uLen isTour n
  let w_eff := wEff isTour (undirected w)
  have hU_le_n : Ulen ≤ n := by cases isTour <;> dsimp [Ulen, uLen] <;> omega
  let setup : List Instruction := [.nminus N_LIM N_M N_ONE, .nset N_I 0]
  have hst_setup : ∀ c ∈ setup, isStraightInstr c = true := by
    intro c h; simp [setup] at h; rcases h with rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit setup s
  have hr1 : Reaches prog w oracle limit s 2 s1 :=
    reaches_straight setup s hc.seq_left hst_setup hpc
  have hs1pc : s1.pc = off + 2 := by rw [execStraight_pc setup hst_setup, hpc]; rfl
  have hc_outer := hc.seq_right.seq_left
  let OuterInv (k : ℕ) (st : Registers) : Prop :=
    k ≤ Ulen ∧
    BaseEnv n st ∧
    st.realReg R_W = W_eff ∧
    st.natReg N_M = Ulen ∧
    st.realReg R_M_REAL = (Ulen : ℝ) ∧
    st.natReg N_OUT_IDX = startOut isTour ∧
    st.natReg N_LIM = Ulen - 1 ∧
    st.natReg N_I = Ulen - k ∧
    (∀ a ≥ 64, st.natReg a = s.natReg a) ∧
    (∀ i < Ulen - k, ∀ j < Ulen, st.query (i, j) = w_eff (s.natReg (2 * n + 64 + i)) (s.natReg (2 * n + 64 + j)))
  have hinv_init : OuterInv Ulen s1 := by
    refine ⟨le_refl Ulen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> simp [s1, setup, execStraight, advance, Function.update,
        henv.hN, henv.hOne, henv.hZero, henv.hTwo, henv.hThree,
        henv.hOutBase, henv.hActBase, henv.hROne, henv.hRSix, henv.hRThree]
    · simp [s1, setup, execStraight, advance, hW]
    · simp [s1, setup, execStraight, advance, Function.update, hM, Ulen]
    · simp [s1, setup, execStraight, advance, hMR, Ulen]
    · simp [s1, setup, execStraight, advance, Function.update, hOI]
    · simp [s1, setup, execStraight, advance, Function.update, hM, henv.hOne, Ulen]
    · simp [s1, setup, execStraight, advance, Function.update]
    · intro a ha
      have hne1 : a ≠ N_I := by dsimp [N_I]; omega
      have hne2 : a ≠ N_LIM := by dsimp [N_LIM]; omega
      simp [s1, setup, execStraight, advance, Function.update_of_ne hne1, Function.update_of_ne hne2]
    · intro i hi; omega
  have hst_inbody : ∀ c ∈ initQueryInnerBody isTour, isStraightInstr c = true := by
    intro c h
    simp only [initQueryInnerBody, List.mem_append] at h
    rcases h with (h | h) | h
    · simp at h; rcases h with rfl | rfl <;> rfl
    · exact evalWeight_straight isTour R_VAL N_U N_V c h
    · simp at h; rcases h with rfl | rfl <;> rfl
  have hinbody_len : (initQueryInnerBody isTour).length ≤ 9 := by
    cases isTour <;> simp [initQueryInnerBody, evalWeight]
  have houter := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_outer
    OuterInv (11 * Ulen + 6)
    (fun st h => by rcases h with ⟨_, _, _, _, _, _, hlim, hi, _, _⟩; rw [hi, hlim]; omega)
    (fun k st hinv _ => by
      rcases hinv with ⟨hk, hbe, hW', hM', hMR', hOI', hLim, hI, hhi, hq⟩
      have hi_lt : Ulen - (k + 1) < Ulen := by omega
      refine ⟨by rw [hI, hLim]; omega, ?_⟩
      have hc_ob := hc_outer.whileLeN_body
      let pre : List Instruction := [.nplus N_ADDR1 N_ACT_BASE N_I, .nload N_U N_ADDR1, .nset N_J 0]
      have hst_pre : ∀ c ∈ pre, isStraightInstr c = true := by
        intro c h; simp [pre] at h; rcases h with rfl | rfl | rfl <;> rfl
      let st1 := execStraight w oracle limit pre {st with pc := off + 2 + 1}
      have hr_pre : Reaches prog w oracle limit {st with pc := off + 2 + 1} 3 st1 :=
        reaches_straight pre _ hc_ob.seq_left hst_pre rfl
      have hst1pc : st1.pc = off + 2 + 1 + 3 := by rw [execStraight_pc pre hst_pre]; rfl
      have hst1_nr : st1.natReg =
          Function.update (Function.update (Function.update st.natReg N_ADDR1 (2 * n + 64 + (Ulen - (k + 1))))
            N_U (s.natReg (2 * n + 64 + (Ulen - (k + 1))))) N_J 0 := by
        have hne : 2 * n + 64 + (Ulen - (k + 1)) ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
        simp [st1, pre, execStraight, advance, hbe.hActBase, hI, Function.update_of_ne hne,
          hhi (2 * n + 64 + (Ulen - (k + 1))) (by omega)]
      have hst1_rr : st1.realReg = st.realReg := rfl
      have hst1_q : st1.query = st.query := rfl
      have hc_in := hc_ob.seq_right.seq_left
      let InnerInv (jrem : ℕ) (st' : Registers) : Prop :=
        jrem ≤ Ulen ∧
        BaseEnv n st' ∧
        st'.realReg R_W = W_eff ∧
        st'.natReg N_M = Ulen ∧
        st'.realReg R_M_REAL = (Ulen : ℝ) ∧
        st'.natReg N_OUT_IDX = startOut isTour ∧
        st'.natReg N_LIM = Ulen - 1 ∧
        st'.natReg N_I = Ulen - (k + 1) ∧
        st'.natReg N_U = s.natReg (2 * n + 64 + (Ulen - (k + 1))) ∧
        st'.natReg N_J = Ulen - jrem ∧
        (∀ a ≥ 64, st'.natReg a = s.natReg a) ∧
        (∀ i < Ulen - (k + 1), ∀ j < Ulen, st'.query (i, j) = w_eff (s.natReg (2 * n + 64 + i)) (s.natReg (2 * n + 64 + j))) ∧
        (∀ j < Ulen - jrem, st'.query (Ulen - (k + 1), j) = w_eff (s.natReg (2 * n + 64 + (Ulen - (k + 1)))) (s.natReg (2 * n + 64 + j)))
      have hinner_init : InnerInv Ulen st1 := by
        refine ⟨le_refl Ulen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · rw [hst1_nr]; simp [hbe.hN]
          · rw [hst1_nr]; simp [hbe.hOne]
          · rw [hst1_nr]; simp [hbe.hZero]
          · rw [hst1_nr]; simp [hbe.hTwo]
          · rw [hst1_nr]; simp [hbe.hThree]
          · rw [hst1_nr]; simp [hbe.hOutBase]
          · rw [hst1_nr]; simp [hbe.hActBase]
          · rw [hst1_rr]; exact hbe.hROne
          · rw [hst1_rr]; exact hbe.hRSix
          · rw [hst1_rr]; exact hbe.hRThree
        · rw [hst1_rr]; exact hW'
        · rw [hst1_nr]; simp [hM']
        · rw [hst1_rr]; exact hMR'
        · rw [hst1_nr]; simp [hOI']
        · rw [hst1_nr]; simp [hLim]
        · rw [hst1_nr]; simp [hI]
        · rw [hst1_nr]; simp
        · rw [hst1_nr]; simp
        · intro a ha
          rw [hst1_nr]
          have h1 : a ≠ N_J := by dsimp [N_J]; omega
          have h2 : a ≠ N_U := by dsimp [N_U]; omega
          have h3 : a ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
          rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
          exact hhi a ha
        · rw [hst1_q]; exact hq
        · intro j hj; omega
      have hinner := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_in
        InnerInv 9
        (fun st' h => by rcases h with ⟨_, _, _, _, _, _, hl, _, _, hj, _, _, _⟩; rw [hj, hl]; omega)
        (fun jrem st' hinv' _ => by
          rcases hinv' with ⟨hjrem, hbe', hW2, hM2, hMR2, hOI2, hLim2, hI2, hU2, hJ2, hhi2, hq1, hq2⟩
          refine ⟨by rw [hJ2, hLim2]; omega, ?_⟩
          let baseS := {st' with pc := off + 2 + 1 + 3 + 1}
          let p1 := execStraight w oracle limit [.nplus N_ADDR2 N_ACT_BASE N_J, .nload N_V N_ADDR2] baseS
          have hp1_nr : p1.natReg =
              Function.update (Function.update st'.natReg N_ADDR2 (2 * n + 64 + (Ulen - (jrem + 1))))
                N_V (s.natReg (2 * n + 64 + (Ulen - (jrem + 1)))) := by
            have hne : 2 * n + 64 + (Ulen - (jrem + 1)) ≠ N_ADDR2 := by dsimp [N_ADDR2]; omega
            simp [p1, baseS, execStraight, advance, hbe'.hActBase, hJ2, Function.update_of_ne hne,
              hhi2 (2 * n + 64 + (Ulen - (jrem + 1))) (by omega)]
          have hp1_rr : p1.realReg = st'.realReg := rfl
          have hp1_q : p1.query = st'.query := rfl
          let p2 := execStraight w oracle limit (evalWeight isTour R_VAL N_U N_V) p1
          have hp2 := execStraight_evalWeight isTour R_VAL N_U N_V (by decide) w oracle limit p1
            (by rw [hp1_nr]; simp [hbe'.hZero])
          rcases hp2 with ⟨hp2_nr, hp2_q, hp2_val, hp2_rr⟩
          change p2.natReg = p1.natReg at hp2_nr
          change p2.query = p1.query at hp2_q
          change p2.realReg R_VAL = wEff isTour (undirected w) (p1.natReg N_U) (p1.natReg N_V) at hp2_val
          have hp2_u : p1.natReg N_U = s.natReg (2 * n + 64 + (Ulen - (k + 1))) := by
            rw [hp1_nr]; simp [hU2]
          have hp2_v : p1.natReg N_V = s.natReg (2 * n + 64 + (Ulen - (jrem + 1))) := by
            rw [hp1_nr]; simp
          rw [hp2_u, hp2_v] at hp2_val
          let st2 := execStraight w oracle limit (initQueryInnerBody isTour) baseS
          have hst2_eq : st2 = execStraight w oracle limit [.queryEntry N_I N_J R_VAL, .nplus N_J N_J N_ONE] p2 := by
            simp only [st2, initQueryInnerBody, execStraight_append, p1, p2]
          have hst2_nr : st2.natReg = Function.update p1.natReg N_J (Ulen - jrem) := by
            rw [hst2_eq]
            simp only [execStraight, advance, hp2_nr, hp1_nr,
              Function.update_of_ne (show N_J ≠ N_V by decide),
              Function.update_of_ne (show N_J ≠ N_ADDR2 by decide),
              Function.update_of_ne (show N_ONE ≠ N_V by decide),
              Function.update_of_ne (show N_ONE ≠ N_ADDR2 by decide),
              hJ2, hbe'.hOne]
            congr 1; omega
          have hst2_rr : st2.realReg = p2.realReg := by rw [hst2_eq]; rfl
          have hst2_q : st2.query = Function.update st'.query (Ulen - (k + 1), Ulen - (jrem + 1))
              (w_eff (s.natReg (2 * n + 64 + (Ulen - (k + 1)))) (s.natReg (2 * n + 64 + (Ulen - (jrem + 1))))) := by
            rw [hst2_eq]
            simp only [execStraight, advance, hp2_q, hp1_q, hp2_nr, hp1_nr,
              Function.update_of_ne (show N_I ≠ N_V by decide),
              Function.update_of_ne (show N_I ≠ N_ADDR2 by decide),
              Function.update_of_ne (show N_J ≠ N_V by decide),
              Function.update_of_ne (show N_J ≠ N_ADDR2 by decide),
              hI2, hJ2, hp2_val]
            rfl
          have hr_ib : Reaches prog w oracle limit baseS (initQueryInnerBody isTour).length st2 :=
            reaches_straight (initQueryInnerBody isTour) baseS hc_in.whileLeN_body hst_inbody rfl
          refine ⟨st2, hr_ib.mono hinbody_len,
            by rw [execStraight_pc (initQueryInnerBody isTour) hst_inbody]; rfl, ?_⟩
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · constructor
            · rw [hst2_nr, hp1_nr]; simp [hbe'.hN]
            · rw [hst2_nr, hp1_nr]; simp [hbe'.hOne]
            · rw [hst2_nr, hp1_nr]; simp [hbe'.hZero]
            · rw [hst2_nr, hp1_nr]; simp [hbe'.hTwo]
            · rw [hst2_nr, hp1_nr]; simp [hbe'.hThree]
            · rw [hst2_nr, hp1_nr]; simp [hbe'.hOutBase]
            · rw [hst2_nr, hp1_nr]; simp [hbe'.hActBase]
            · rw [hst2_rr, hp2_rr R_ONE (by decide) (by decide), hp1_rr]; exact hbe'.hROne
            · rw [hst2_rr, hp2_rr R_SIX (by decide) (by decide), hp1_rr]; exact hbe'.hRSix
            · rw [hst2_rr, hp2_rr R_THREE (by decide) (by decide), hp1_rr]; exact hbe'.hRThree
          · rw [hst2_rr, hp2_rr R_W (by decide) (by decide), hp1_rr]; exact hW2
          · rw [hst2_nr, hp1_nr]; simp [hM2]
          · rw [hst2_rr, hp2_rr R_M_REAL (by decide) (by decide), hp1_rr]; exact hMR2
          · rw [hst2_nr, hp1_nr]; simp [hOI2]
          · rw [hst2_nr, hp1_nr]; simp [hLim2]
          · rw [hst2_nr, hp1_nr]; simp [hI2]
          · rw [hst2_nr, hp1_nr]; simp [hU2]
          · rw [hst2_nr, Function.update_self]
          · intro a ha
            rw [hst2_nr, hp1_nr]
            have h1 : a ≠ N_J := by dsimp [N_J]; omega
            have h2 : a ≠ N_V := by dsimp [N_V]; omega
            have h3 : a ≠ N_ADDR2 := by dsimp [N_ADDR2]; omega
            rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
            exact hhi2 a ha
          · intro i hi j hj
            rw [hst2_q, Function.update_of_ne]
            · exact hq1 i hi j hj
            · intro heq; injection heq with h1 _; omega
          · intro j hj
            rw [hst2_q]
            by_cases heq : j = Ulen - (jrem + 1)
            · subst heq; simp
            · rw [Function.update_of_ne]
              · exact hq2 j (by omega)
              · intro hpair; injection hpair with _ h2; exact heq h2)
        Ulen st1 hinner_init hst1pc
      obtain ⟨st_in, hr_in, hpc_in, hinv_in⟩ := hinner
      rcases hinv_in with ⟨_, hbe_in, hW_in, hM_in, hMR_in, hOI_in, hLim_in, hI_in, _, _, hhi_in, hq1_in, hq2_in⟩
      dsimp only at hW_in hM_in hMR_in hOI_in hLim_in hI_in hhi_in hq1_in hq2_in
      have hbe_in' := hbe_in.of_with_pc
      let incI : List Instruction := [.nplus N_I N_I N_ONE]
      have hst_incI : ∀ c ∈ incI, isStraightInstr c = true := by
        intro c h; simp [incI] at h; subst h; rfl
      have hc_incI : Contains prog (off + 2 + 1 + 3 + (whileLeN N_J N_LIM (initQueryInnerBody isTour)).length) incI := by
        simpa [Nat.add_assoc] using hc_ob.seq_right.seq_right
      let st_end := execStraight w oracle limit incI st_in
      have hr_incI : Reaches prog w oracle limit st_in 1 st_end :=
        reaches_straight incI st_in hc_incI hst_incI (by simpa [Nat.add_assoc] using hpc_in)
      refine ⟨st_end, ((hr_pre.trans hr_in).trans hr_incI).mono (by omega), ?_, ?_⟩
      · rw [execStraight_pc incI hst_incI, hpc_in]
        simp [initQueryOuterBody, incI]; omega
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor <;> simp [st_end, incI, execStraight, advance, Function.update,
            hbe_in'.hN, hbe_in'.hOne, hbe_in'.hZero, hbe_in'.hTwo, hbe_in'.hThree,
            hbe_in'.hOutBase, hbe_in'.hActBase, hbe_in'.hROne, hbe_in'.hRSix, hbe_in'.hRThree]
        · simpa [st_end, incI, execStraight, advance] using hW_in
        · simp [st_end, incI, execStraight, advance, Function.update, hM_in]
        · simpa [st_end, incI, execStraight, advance] using hMR_in
        · simp [st_end, incI, execStraight, advance, Function.update, hOI_in]
        · simp [st_end, incI, execStraight, advance, Function.update, hLim_in]
        · simp [st_end, incI, execStraight, advance, Function.update, hI_in, hbe_in'.hOne]; omega
        · intro a ha
          have hne : a ≠ N_I := by dsimp [N_I]; omega
          simp only [st_end, incI, execStraight, advance, Function.update_of_ne hne]
          exact hhi_in a ha
        · intro i hi j hj
          simp only [st_end, incI, execStraight, advance]
          by_cases heq : i = Ulen - (k + 1)
          · subst heq; exact hq2_in j (by omega)
          · exact hq1_in i (by omega) j hj)
    Ulen s1 hinv_init hs1pc
  obtain ⟨s2, hr_out, hs2pc, hinv2⟩ := houter
  rcases hinv2 with ⟨_, hbe2, hW2, hM2, hMR2, hOI2, _, _, hhi2, hq2⟩
  dsimp only at hW2 hM2 hMR2 hOI2 hhi2 hq2
  have hbe2' := hbe2.of_with_pc
  -- Now run initQueryPost!
  have hc_post : Contains prog (off + 2 + (whileLeN N_I N_LIM (initQueryOuterBody isTour)).length) initQueryPost := by
    simpa [Nat.add_assoc] using hc.seq_right.seq_right
  have hst_post : ∀ c ∈ initQueryPost, isStraightInstr c = true := by
    intro c h; simp [initQueryPost] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s3 := execStraight w oracle limit initQueryPost s2
  have hr_post : Reaches prog w oracle limit s2 initQueryPost.length s3 :=
    reaches_straight initQueryPost s2 hc_post hst_post (by simpa [Nat.add_assoc] using hs2pc)
  -- Apply oracle_pullback to the query result!
  let pq := oracle Ulen (fun i j => s2.query (i, j))
  let p := pq.1
  let q := pq.2
  have hU_eq : readSlice s2.natReg (2 * n + 64) Ulen = uVerts isTour n := by
    rw [← hA]
    exact readSlice_eq_of_eq (fun i _ => hhi2 (2 * n + 64 + i) (by omega))
  have hq_match : ∀ i < (uVerts isTour n).length, ∀ j < (uVerts isTour n).length,
      undirected (fun i j => s2.query (i, j)) i j =
        w_eff ((uVerts isTour n).getD i 0) ((uVerts isTour n).getD j 0) := by
    intro i hi j hj
    have hi' : i < Ulen := by simpa [uVerts_length] using hi
    have hj' : j < Ulen := by simpa [uVerts_length] using hj
    simp only [undirected]
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, hq2 i (by omega) j hj',
          ← hA, readSlice_getD _ _ _ i hi', readSlice_getD _ _ _ j hj']
    · rw [min_eq_right hle, max_eq_left hle, hq2 j (by omega) i hi',
          ← hA, readSlice_getD _ _ _ i hi', readSlice_getD _ _ _ j hj']
      exact wEff_symm isTour (undirected w) (undirected_symm w) _ _
  have hpull := oracle_pullback horacle (uVerts isTour n) (uVerts_nodup isTour n)
    (by simp [uVerts_length]; omega) (fun i j => s2.query (i, j)) w_eff hq_match
  simp only [uVerts_length] at hpull
  rcases hpull with ⟨hp_lt, hq_lt, r, hr_s, hr_f, hr_min⟩
  -- Step initQueryPost in clean chunks
  let a0 := s.natReg (2 * n + 64 + p)
  let b0 := s.natReg (2 * n + 64 + q)
  have ha0_eq : (uVerts isTour n).getD p 0 = a0 := by
    rw [← hA, readSlice_getD _ _ _ p hp_lt]
  have hb0_eq : (uVerts isTour n).getD q 0 = b0 := by
    rw [← hA, readSlice_getD _ _ _ q hq_lt]
  let t1 := advance (.ask N_M N_P N_Q) s2 w oracle limit
  have ht1_nr : t1.natReg = Function.update (Function.update s2.natReg N_P p) N_Q q := by
    have hcond : Ulen ≤ limit := hlim
    simp [t1, advance, hM2, hcond, p, q, pq]
  have ht1_rr : t1.realReg = s2.realReg := rfl
  let t2 := execStraight w oracle limit
    [.nplus N_ADDR1 N_ACT_BASE N_P, .nload N_ACURR N_ADDR1,
     .nplus N_ADDR2 N_ACT_BASE N_Q, .nload N_B N_ADDR2] t1
  have ht2_nr : t2.natReg =
      Function.update (Function.update (Function.update (Function.update t1.natReg
        N_ADDR1 (2 * n + 64 + p)) N_ACURR a0) N_ADDR2 (2 * n + 64 + q)) N_B b0 := by
    have hne1 : 2 * n + 64 + p ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
    have hne2 : 2 * n + 64 + p ≠ N_Q := by dsimp [N_Q]; omega
    have hne3 : 2 * n + 64 + p ≠ N_P := by dsimp [N_P]; omega
    have hne4 : 2 * n + 64 + q ≠ N_ADDR2 := by dsimp [N_ADDR2]; omega
    have hne5 : 2 * n + 64 + q ≠ N_ACURR := by dsimp [N_ACURR]; omega
    have hne6 : 2 * n + 64 + q ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
    have hne7 : 2 * n + 64 + q ≠ N_Q := by dsimp [N_Q]; omega
    have hne8 : 2 * n + 64 + q ≠ N_P := by dsimp [N_P]; omega
    simp [t2, execStraight, advance, ht1_nr, hbe2'.hActBase,
      Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3,
      Function.update_of_ne hne4, Function.update_of_ne hne5, Function.update_of_ne hne6,
      Function.update_of_ne hne7, Function.update_of_ne hne8,
      hhi2 (2 * n + 64 + p) (by omega), hhi2 (2 * n + 64 + q) (by omega), a0, b0]
  have ht2_rr : t2.realReg = s2.realReg := rfl
  let t3 := execStraight w oracle limit
    [.nplus N_ADDR1 N_OUT_BASE N_OUT_IDX, .nstore N_ADDR1 N_ACURR,
     .nplus N_OUT_IDX N_OUT_IDX N_ONE, .nminus N_M N_M N_ONE,
     .rminus R_M_REAL R_M_REAL R_ONE] t2
  have ht3_nr : t3.natReg =
      Function.update (Function.update (Function.update (Function.update t2.natReg
        N_ADDR1 (n + 64 + startOut isTour)) (n + 64 + startOut isTour) a0)
        N_OUT_IDX (startOut isTour + 1)) N_M (Ulen - 1) := by
    have hne_out : ∀ r < 64, r ≠ n + 64 + startOut isTour := fun r hr => by omega
    simp [t3, execStraight, advance, ht2_nr, ht1_nr, hbe2'.hOutBase, hbe2'.hOne, hOI2, hM2,
      hne_out N_OUT_IDX (by decide), hne_out N_ONE (by decide), hne_out N_M (by decide)]
  have ht3_rr : t3.realReg = Function.update s2.realReg R_M_REAL ((Ulen - 1 : ℕ) : ℝ) := by
    have hcast : (Ulen : ℝ) - 1 = ((Ulen - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    simp [t3, execStraight, advance, ht2_rr, hMR2, hbe2'.hROne, hcast]
  have hs3_eq : s3 = execStraight w oracle limit
    [.nplus N_ADDR2 N_ACT_BASE N_M, .nload N_TMP1 N_ADDR2,
     .nplus N_ADDR1 N_ACT_BASE N_P, .nstore N_ADDR1 N_TMP1] t3 := rfl
  have hs3_nr : s3.natReg =
      Function.update (Function.update (Function.update (Function.update t3.natReg
        N_ADDR2 (2 * n + 64 + (Ulen - 1))) N_TMP1 (s.natReg (2 * n + 64 + (Ulen - 1))))
        N_ADDR1 (2 * n + 64 + p)) (2 * n + 64 + p) (s.natReg (2 * n + 64 + (Ulen - 1))) := by
    have hgt : ∀ r < 64, r ≠ 2 * n + 64 + (Ulen - 1) := fun r hr => by omega
    have hne_o : 2 * n + 64 + (Ulen - 1) ≠ n + 64 + startOut isTour := by
      cases isTour <;> dsimp [startOut] <;> omega
    have hne_p : N_P ≠ n + 64 + startOut isTour := by dsimp [N_P]; omega
    have hne_ab : N_ACT_BASE ≠ n + 64 + startOut isTour := by dsimp [N_ACT_BASE]; omega
    rw [hs3_eq]
    simp [execStraight, advance, ht3_nr, ht2_nr, ht1_nr, hbe2'.hActBase,
      Function.update_of_ne (hgt N_ADDR2 (by decide)).symm,
      Function.update_of_ne (hgt N_M (by decide)).symm,
      Function.update_of_ne (hgt N_OUT_IDX (by decide)).symm,
      Function.update_of_ne hne_o,
      Function.update_of_ne (hgt N_ADDR1 (by decide)).symm,
      Function.update_of_ne (hgt N_B (by decide)).symm,
      Function.update_of_ne (hgt N_ACURR (by decide)).symm,
      Function.update_of_ne (hgt N_Q (by decide)).symm,
      Function.update_of_ne (hgt N_P (by decide)).symm,
      Function.update_of_ne hne_p, Function.update_of_ne hne_ab,
      hhi2 (2 * n + 64 + (Ulen - 1)) (by omega)]
  have hs3_rr : s3.realReg = Function.update s2.realReg R_M_REAL ((Ulen - 1 : ℕ) : ℝ) := by
    rw [hs3_eq]; exact ht3_rr
  have hpres : ∀ r < 64, r ≠ N_ADDR1 → r ≠ N_ADDR2 → r ≠ N_TMP1 → r ≠ N_M → r ≠ N_OUT_IDX →
      r ≠ N_B → r ≠ N_ACURR → r ≠ N_Q → r ≠ N_P → s3.natReg r = s2.natReg r := by
    intro r hr h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [hs3_nr, ht3_nr, ht2_nr, ht1_nr]
    rw [Function.update_of_ne (by omega), Function.update_of_ne h1, Function.update_of_ne h3,
        Function.update_of_ne h2, Function.update_of_ne h4, Function.update_of_ne h5,
        Function.update_of_ne (by omega), Function.update_of_ne h1, Function.update_of_ne h6,
        Function.update_of_ne h2, Function.update_of_ne h7, Function.update_of_ne h1,
        Function.update_of_ne h8, Function.update_of_ne h9]
  have hm_eq : Ulen - 3 + 2 = Ulen - 1 := by omega
  have hplen_eq : Ulen - (Ulen - 3 + 2) = 1 := by omega
  have hP_eq : readSlice s3.natReg (n + 64 + startOut isTour) (Ulen - (Ulen - 3 + 2)) = [a0] := by
    rw [hplen_eq]
    simp only [readSlice, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    congr 1
    rw [hs3_nr, ht3_nr]
    have hne1 : n + 64 + startOut isTour ≠ 2 * n + 64 + p := by cases isTour <;> dsimp [startOut] <;> omega
    have hne2 : n + 64 + startOut isTour ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
    have hne3 : n + 64 + startOut isTour ≠ N_TMP1 := by dsimp [N_TMP1]; omega
    have hne4 : n + 64 + startOut isTour ≠ N_ADDR2 := by dsimp [N_ADDR2]; omega
    have hne5 : n + 64 + startOut isTour ≠ N_M := by dsimp [N_M]; omega
    have hne6 : n + 64 + startOut isTour ≠ N_OUT_IDX := by dsimp [N_OUT_IDX]; omega
    simp [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3,
      Function.update_of_ne hne4, Function.update_of_ne hne5, Function.update_of_ne hne6]
  have hA_eq : readSlice s3.natReg (2 * n + 64) (Ulen - 3 + 2) =
      ((uVerts isTour n).set p ((uVerts isTour n).getD (Ulen - 1) 0)).take (Ulen - 1) := by
    have hUeq : uLen isTour n = Ulen - 1 + 1 := by dsimp [Ulen]; omega
    rw [hm_eq, ← hA, hUeq, ← readSlice_swap_delete s.natReg (2 * n + 64) (Ulen - 1) p]
    apply readSlice_eq_of_eq
    intro i hi
    rw [hs3_nr]
    by_cases hip : i = p
    · subst hip; simp
    · have hne1 : 2 * n + 64 + i ≠ 2 * n + 64 + p := by omega
      rw [Function.update_of_ne hne1, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
          Function.update_of_ne (by dsimp [N_TMP1]; omega),
          Function.update_of_ne (by dsimp [N_ADDR2]; omega), ht3_nr]
      rw [Function.update_of_ne (by dsimp [N_M]; omega),
          Function.update_of_ne (by dsimp [N_OUT_IDX]; omega),
          Function.update_of_ne (by cases isTour <;> dsimp [startOut] <;> omega),
          Function.update_of_ne (by dsimp [N_ADDR1]; omega), ht2_nr]
      rw [Function.update_of_ne (by dsimp [N_B]; omega),
          Function.update_of_ne (by dsimp [N_ADDR2]; omega),
          Function.update_of_ne (by dsimp [N_ACURR]; omega),
          Function.update_of_ne (by dsimp [N_ADDR1]; omega), ht1_nr]
      rw [Function.update_of_ne (by dsimp [N_Q]; omega),
          Function.update_of_ne (by dsimp [N_P]; omega), hhi2 (2 * n + 64 + i) (by omega)]
      rw [Function.update_of_ne hne1]
  have hA_perm : (readSlice s3.natReg (2 * n + 64) (Ulen - 3 + 2)).Perm
      ((uVerts isTour n).erase a0) := by
    rw [hA_eq, ← ha0_eq]
    have := swap_delete_perm (A := uVerts isTour n) (p := p) (by simpa using hp_lt)
    simpa [uVerts_length] using this
  have ha0_mem : a0 ∈ uVerts isTour n := by
    rw [← ha0_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hp_lt)]
    exact List.getElem_mem _
  have hb0_mem_U : b0 ∈ uVerts isTour n := by
    rw [← hb0_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hq_lt)]
    exact List.getElem_mem _
  have hab_ne : a0 ≠ b0 := by
    have hr_nd : r.vertices.Nodup := hr_min.1.nodup_iff.mpr (uVerts_nodup isTour n)
    simp only [Route.vertices, List.nodup_cons, List.mem_append, List.mem_singleton] at hr_nd
    intro heq
    apply hr_nd.1
    right
    rw [hr_s, hr_f, ha0_eq, hb0_eq, heq]
  have hacurr_eq : s3.natReg N_ACURR = a0 := by
    rw [hs3_nr, ht3_nr, ht2_nr]
    repeat rw [Function.update_of_ne (by dsimp [N_ACURR, N_ADDR1, N_ADDR2, N_TMP1, N_M, N_OUT_IDX, N_B]; omega)]
    simp
  have hb_eq : s3.natReg N_B = b0 := by
    rw [hs3_nr, ht3_nr, ht2_nr]
    repeat rw [Function.update_of_ne (by dsimp [N_B, N_ADDR1, N_ADDR2, N_TMP1, N_M, N_OUT_IDX]; omega)]
    simp
  refine ⟨s3, ((hr1.trans hr_out).trans hr_post).mono ?_, ?_, ?_⟩
  · have hq : Ulen * (11 * Ulen + 6 + 2) ≤ 12 * n * n + 10 * n := by nlinarith only [hU_le_n]
    have hlen_post : initQueryPost.length = 14 := rfl
    omega
  · rw [execStraight_pc initQueryPost hst_post, hs2pc]
    simp [initQueryProg, Nat.add_assoc]
  · -- Prove MainInv (Ulen - 3) s3!
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · rw [hpres N_N (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe2'.hN
      · rw [hpres N_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe2'.hOne
      · rw [hpres N_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe2'.hZero
      · rw [hpres N_TWO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe2'.hTwo
      · rw [hpres N_THREE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe2'.hThree
      · rw [hpres N_OUT_BASE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe2'.hOutBase
      · rw [hpres N_ACT_BASE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe2'.hActBase
      · rw [hs3_rr, Function.update_of_ne (by decide)]; exact hbe2'.hROne
      · rw [hs3_rr, Function.update_of_ne (by decide)]; exact hbe2'.hRSix
      · rw [hs3_rr, Function.update_of_ne (by decide)]; exact hbe2'.hRThree
    · rw [hs3_rr, Function.update_of_ne (by decide)]; exact hW2
    · intro ht
      rw [hs3_nr, ht3_nr, ht2_nr, ht1_nr]
      have hne_s : n + 64 ≠ n + 64 + startOut isTour := by simp [startOut, ht]
      repeat rw [Function.update_of_ne (by dsimp [N_ADDR1, N_ADDR2, N_TMP1, N_M, N_OUT_IDX, N_B, N_ACURR, N_Q, N_P]; omega)]
      rw [hhi2 (n + 64) (by omega)]
      exact h0 ht
    · rw [hs3_nr, ht3_nr]
      have hne : N_M ≠ 2 * n + 64 + p := by dsimp [N_M]; omega
      simp only [Function.update_of_ne hne, Function.update_of_ne (show N_M ≠ N_ADDR1 by decide),
        Function.update_of_ne (show N_M ≠ N_TMP1 by decide), Function.update_of_ne (show N_M ≠ N_ADDR2 by decide),
        Function.update_self]
      dsimp [Ulen]; omega
    · rw [hs3_rr, Function.update_self, hm_eq]
    · rw [hs3_nr, ht3_nr]
      have hne : N_OUT_IDX ≠ 2 * n + 64 + p := by dsimp [N_OUT_IDX]; omega
      simp only [Function.update_of_ne hne, Function.update_of_ne (show N_OUT_IDX ≠ N_ADDR1 by decide),
        Function.update_of_ne (show N_OUT_IDX ≠ N_TMP1 by decide),
        Function.update_of_ne (show N_OUT_IDX ≠ N_ADDR2 by decide),
        Function.update_of_ne (show N_OUT_IDX ≠ N_M by decide), Function.update_self]
      omega
    · rw [hP_eq, hacurr_eq]; rfl
    · rw [hP_eq]
      exact (List.Perm.cons a0 hA_perm).trans (List.perm_cons_erase ha0_mem).symm
    · rw [hb_eq]
      exact hA_perm.mem_iff.mpr ((List.mem_erase_of_ne hab_ne.symm).mpr hb0_mem_U)
    · rw [hP_eq, hb_eq]
      have hr_s' : r.start = a0 := by rw [hr_s, ha0_eq]
      have hr_f' : r.finish = b0 := by rw [hr_f, hb0_eq]
      have hr_mid_ne : r.middle ≠ [] := by
        intro hnil
        have hlen := hr_min.1.length_eq
        simp [Route.vertices, hnil, uVerts_length] at hlen
        omega
      cases hmid : r.middle with
      | nil => exact absurd hmid hr_mid_ne
      | cons x xs =>
        let q₀ : Route ℕ := ⟨x, xs, r.finish⟩
        have hr_verts : r.vertices = a0 :: q₀.vertices := by
          simp [Route.vertices, hr_s', hmid, q₀]
        have hq₀_perm : q₀.vertices.Perm (readSlice s3.natReg (2 * n + 64) (Ulen - 3 + 2)) := by
          have h1 : (a0 :: q₀.vertices).Perm (a0 :: (uVerts isTour n).erase a0) := by
            rw [← hr_verts]
            exact hr_min.1.trans (List.perm_cons_erase ha0_mem)
          exact ((List.perm_cons a0).mp h1).trans hA_perm.symm
        refine ⟨q₀, hq₀_perm, hr_f', fun t ht => ?_⟩
        have hlen_t : 2 ≤ t.length := by rw [ht.length_eq, uVerts_length]; omega
        obtain ⟨rt, hrt, _, _⟩ := exists_route_of_length_ge_two t hlen_t
        have hle := hr_min.2 rt (hrt ▸ ht)
        dsimp only at hle
        rw [route_cost_eq_pathCost, route_cost_eq_pathCost, hrt] at hle
        simpa [List.singleton_append, ← hr_verts] using hle

lemma spec_mainQueryFill {prog off isTour n w oracle limit W_eff m a b}
    (hc : Contains prog off (seq mainLoopSetup (whileLeN N_I N_LIM (mainQueryOuterBody isTour))))
    (hm : 3 ≤ m) (hmn : m ≤ n) (s : Registers) (hpc : s.pc = off)
    (henv : BaseEnv n s) (hW : s.realReg R_W = W_eff)
    (hM : s.natReg N_M = m) (hMR : s.realReg R_M_REAL = (m : ℝ))
    (ha : s.natReg N_ACURR = a) (hb : s.natReg N_B = b) :
    let M := (6 * (m : ℝ) + 1) * (W_eff + 1)
    let w_eff := wEff isTour (undirected w)
    ∃ s', Reaches prog w oracle limit s (30 * n * n + 20 * n + 20) s' ∧
      s'.pc = off + (seq mainLoopSetup (whileLeN N_I N_LIM (mainQueryOuterBody isTour))).length ∧
      BaseEnv n s' ∧
      s'.realReg R_W = W_eff ∧
      s'.natReg N_M = m ∧
      s'.realReg R_M_REAL = (m : ℝ) ∧
      s'.natReg N_OUT_IDX = s.natReg N_OUT_IDX ∧
      s'.natReg N_ACURR = a ∧
      s'.natReg N_B = b ∧
      (∀ x ≥ 64, s'.natReg x = s.natReg x) ∧
      (∀ i < m, ∀ j < m,
        s'.query (i, j) = shifted w_eff (pin w_eff a b M)
          (s.natReg (2 * n + 64 + i)) (s.natReg (2 * n + 64 + j))) := by
  intro M w_eff
  have hst_setup : ∀ c ∈ mainLoopSetup, isStraightInstr c = true := by
    intro c h; simp [mainLoopSetup] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit mainLoopSetup s
  have hr1 : Reaches prog w oracle limit s 6 s1 :=
    reaches_straight mainLoopSetup s hc.seq_left hst_setup hpc
  have hs1pc : s1.pc = off + 6 := by rw [execStraight_pc mainLoopSetup hst_setup, hpc]; rfl
  have hs1_nr : s1.natReg = Function.update (Function.update s.natReg N_LIM (m - 1)) N_I 0 := by
    simp [s1, mainLoopSetup, execStraight, advance, hM, henv.hOne]
  have hs1_rr : s1.realReg =
      Function.update (Function.update (Function.update (Function.update s.realReg
        R_TMP4 (6 * (m : ℝ))) R_TMP4 (6 * (m : ℝ) + 1)) R_BIGM (W_eff + 1)) R_BIGM M := by
    simp [s1, mainLoopSetup, execStraight, advance, henv.hRSix, henv.hROne, hMR, hW, M]
  have hs1_M : s1.realReg R_BIGM = M := by rw [hs1_rr]; simp
  have hc_outer := hc.seq_right
  let OuterInv (k : ℕ) (st : Registers) : Prop :=
    k ≤ m ∧
    BaseEnv n st ∧
    st.realReg R_W = W_eff ∧
    st.natReg N_M = m ∧
    st.realReg R_M_REAL = (m : ℝ) ∧
    st.natReg N_OUT_IDX = s.natReg N_OUT_IDX ∧
    st.natReg N_ACURR = a ∧
    st.natReg N_B = b ∧
    st.realReg R_BIGM = M ∧
    st.natReg N_LIM = m - 1 ∧
    st.natReg N_I = m - k ∧
    (∀ x ≥ 64, st.natReg x = s.natReg x) ∧
    (∀ i < m - k, ∀ j < m,
      st.query (i, j) = shifted w_eff (pin w_eff a b M)
        (s.natReg (2 * n + 64 + i)) (s.natReg (2 * n + 64 + j)))
  have hinv_init : OuterInv m s1 := by
    refine ⟨le_refl m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs1_M, ?_, ?_, ?_, ?_⟩
    · constructor
      · rw [hs1_nr]; simp [henv.hN]
      · rw [hs1_nr]; simp [henv.hOne]
      · rw [hs1_nr]; simp [henv.hZero]
      · rw [hs1_nr]; simp [henv.hTwo]
      · rw [hs1_nr]; simp [henv.hThree]
      · rw [hs1_nr]; simp [henv.hOutBase]
      · rw [hs1_nr]; simp [henv.hActBase]
      · rw [hs1_rr]; simp [henv.hROne]
      · rw [hs1_rr]; simp [henv.hRSix]
      · rw [hs1_rr]; simp [henv.hRThree]
    · rw [hs1_rr]; simp [hW]
    · rw [hs1_nr]; simp [hM]
    · rw [hs1_rr]; simp [hMR]
    · rw [hs1_nr]; simp
    · rw [hs1_nr]; simp [ha]
    · rw [hs1_nr]; simp [hb]
    · rw [hs1_nr]; simp
    · rw [hs1_nr]; simp
    · intro x hx
      rw [hs1_nr, Function.update_of_ne (by dsimp [N_I]; omega),
          Function.update_of_ne (by dsimp [N_LIM]; omega)]
    · intro i hi; omega
  have houter := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_outer
    OuterInv (28 * m + 12)
    (fun st h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, hlim, hi, _, _⟩; rw [hi, hlim]; omega)
    (fun k st hinv _ => by
      rcases hinv with ⟨hk, hbe, hW', hM', hMR', hOI', ha', hb', hBM', hLim, hI, hhi, hq⟩
      refine ⟨by rw [hI, hLim]; omega, ?_⟩
      have hc_ob := hc_outer.whileLeN_body
      let pre : List Instruction :=
        [.nplus N_ADDR1 N_ACT_BASE N_I, .nload N_U N_ADDR1] ++
        evalWeight isTour R_TMP2 N_ACURR N_U ++
        [.nset N_J 0]
      have hst_pre : ∀ c ∈ pre, isStraightInstr c = true := by
        intro c h
        simp only [pre, List.mem_append] at h
        rcases h with (h | h) | h
        · simp at h; rcases h with rfl | rfl <;> rfl
        · exact evalWeight_straight isTour R_TMP2 N_ACURR N_U c h
        · simp at h; subst h; rfl
      have hpre_len : pre.length ≤ 8 := by cases isTour <;> simp [pre, evalWeight]
      let baseO := {st with pc := off + 6 + 1}
      let p1 := execStraight w oracle limit [.nplus N_ADDR1 N_ACT_BASE N_I, .nload N_U N_ADDR1] baseO
      have hp1_nr : p1.natReg =
          Function.update (Function.update st.natReg N_ADDR1 (2 * n + 64 + (m - (k + 1))))
            N_U (s.natReg (2 * n + 64 + (m - (k + 1)))) := by
        have hne : 2 * n + 64 + (m - (k + 1)) ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
        simp [p1, baseO, execStraight, advance, hbe.hActBase, hI, Function.update_of_ne hne,
          hhi (2 * n + 64 + (m - (k + 1))) (by omega)]
      let p2 := execStraight w oracle limit (evalWeight isTour R_TMP2 N_ACURR N_U) p1
      have hp2 := execStraight_evalWeight isTour R_TMP2 N_ACURR N_U (by decide) w oracle limit p1
        (by rw [hp1_nr]; simp [hbe.hZero])
      rcases hp2 with ⟨hp2_nr, hp2_q, hp2_val, hp2_rr⟩
      change p2.natReg = p1.natReg at hp2_nr
      change p2.query = p1.query at hp2_q
      change p2.realReg R_TMP2 = w_eff (p1.natReg N_ACURR) (p1.natReg N_U) at hp2_val
      have hp1_a : p1.natReg N_ACURR = a := by rw [hp1_nr]; simp [ha']
      have hp1_u : p1.natReg N_U = s.natReg (2 * n + 64 + (m - (k + 1))) := by rw [hp1_nr]; simp
      rw [hp1_a, hp1_u] at hp2_val
      let st1 := execStraight w oracle limit pre baseO
      have hst1_eq : st1 = execStraight w oracle limit [.nset N_J 0] p2 := by
        simp only [st1, pre, execStraight_append, p1, p2]
      have hst1_nr : st1.natReg = Function.update p1.natReg N_J 0 := by
        rw [hst1_eq]; simp [execStraight, advance, hp2_nr]
      have hst1_rr : st1.realReg = p2.realReg := by rw [hst1_eq]; rfl
      have hst1_q : st1.query = st.query := by rw [hst1_eq]; exact hp2_q
      have hr_pre : Reaches prog w oracle limit baseO pre.length st1 :=
        reaches_straight pre baseO hc_ob.seq_left hst_pre rfl
      have hst1pc : st1.pc = off + 6 + 1 + pre.length := execStraight_pc pre hst_pre baseO
      have hc_in := hc_ob.seq_right.seq_left
      let u_val := s.natReg (2 * n + 64 + (m - (k + 1)))
      let InnerInv (jrem : ℕ) (st' : Registers) : Prop :=
        jrem ≤ m ∧
        BaseEnv n st' ∧
        st'.realReg R_W = W_eff ∧
        st'.natReg N_M = m ∧
        st'.realReg R_M_REAL = (m : ℝ) ∧
        st'.natReg N_OUT_IDX = s.natReg N_OUT_IDX ∧
        st'.natReg N_ACURR = a ∧
        st'.natReg N_B = b ∧
        st'.realReg R_BIGM = M ∧
        st'.natReg N_LIM = m - 1 ∧
        st'.natReg N_I = m - (k + 1) ∧
        st'.natReg N_U = u_val ∧
        st'.realReg R_TMP2 = w_eff a u_val ∧
        st'.natReg N_J = m - jrem ∧
        (∀ x ≥ 64, st'.natReg x = s.natReg x) ∧
        (∀ i < m - (k + 1), ∀ j < m,
          st'.query (i, j) = shifted w_eff (pin w_eff a b M)
            (s.natReg (2 * n + 64 + i)) (s.natReg (2 * n + 64 + j))) ∧
        (∀ j < m - jrem,
          st'.query (m - (k + 1), j) = shifted w_eff (pin w_eff a b M)
            u_val (s.natReg (2 * n + 64 + j)))
      have hinner_init : InnerInv m st1 := by
        refine ⟨le_refl m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · rw [hst1_nr, hp1_nr]; simp [hbe.hN]
          · rw [hst1_nr, hp1_nr]; simp [hbe.hOne]
          · rw [hst1_nr, hp1_nr]; simp [hbe.hZero]
          · rw [hst1_nr, hp1_nr]; simp [hbe.hTwo]
          · rw [hst1_nr, hp1_nr]; simp [hbe.hThree]
          · rw [hst1_nr, hp1_nr]; simp [hbe.hOutBase]
          · rw [hst1_nr, hp1_nr]; simp [hbe.hActBase]
          · rw [hst1_rr, hp2_rr R_ONE (by decide) (by decide)]; exact hbe.hROne
          · rw [hst1_rr, hp2_rr R_SIX (by decide) (by decide)]; exact hbe.hRSix
          · rw [hst1_rr, hp2_rr R_THREE (by decide) (by decide)]; exact hbe.hRThree
        · rw [hst1_rr, hp2_rr R_W (by decide) (by decide)]; exact hW'
        · rw [hst1_nr, hp1_nr]; simp [hM']
        · rw [hst1_rr, hp2_rr R_M_REAL (by decide) (by decide)]; exact hMR'
        · rw [hst1_nr, hp1_nr]; simp [hOI']
        · rw [hst1_nr, hp1_nr]; simp [ha']
        · rw [hst1_nr, hp1_nr]; simp [hb']
        · rw [hst1_rr, hp2_rr R_BIGM (by decide) (by decide)]; exact hBM'
        · rw [hst1_nr, hp1_nr]; simp [hLim]
        · rw [hst1_nr, hp1_nr]; simp [hI]
        · rw [hst1_nr, hp1_nr]; simp [u_val]
        · rw [hst1_rr]; exact hp2_val
        · rw [hst1_nr]; simp
        · intro x hx
          rw [hst1_nr, hp1_nr, Function.update_of_ne (by dsimp [N_J]; omega),
              Function.update_of_ne (by dsimp [N_U]; omega),
              Function.update_of_ne (by dsimp [N_ADDR1]; omega)]
          exact hhi x hx
        · rw [hst1_q]; exact hq
        · intro j hj; omega
      have hinner := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_in
        InnerInv 26
        (fun st' h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, hl, _, _, _, hj, _, _, _⟩; rw [hj, hl]; omega)
        (fun jrem st' hinv' _ => by
          rcases hinv' with ⟨hjrem, hbe', hW2, hM2, hMR2, hOI2, ha2, hb2, hBM2, hLim2, hI2, hU2, hT2, hJ2, hhi2, hq1, hq2⟩
          refine ⟨by rw [hJ2, hLim2]; omega, ?_⟩
          have hc_ib := hc_in.whileLeN_body
          let offI := off + 6 + 1 + pre.length + 1
          let part1 : List Instruction :=
            [.nplus N_ADDR2 N_ACT_BASE N_J, .nload N_V N_ADDR2] ++
            evalWeight isTour R_VAL N_U N_V ++
            evalWeight isTour R_TMP3 N_ACURR N_V ++
            [.rminus R_VAL R_VAL R_TMP2, .rminus R_VAL R_VAL R_TMP3]
          have hst_p1 : ∀ c ∈ part1, isStraightInstr c = true := by
            intro c h
            simp only [part1, List.mem_append] at h
            rcases h with ((h | h) | h) | h
            · simp at h; rcases h with rfl | rfl <;> rfl
            · exact evalWeight_straight isTour R_VAL N_U N_V c h
            · exact evalWeight_straight isTour R_TMP3 N_ACURR N_V c h
            · simp at h; rcases h with rfl | rfl <;> rfl
          have hp1_len : part1.length ≤ 14 := by cases isTour <;> simp [part1, evalWeight]
          let baseI := {st' with pc := offI}
          let v_val := s.natReg (2 * n + 64 + (m - (jrem + 1)))
          let qA := execStraight w oracle limit [.nplus N_ADDR2 N_ACT_BASE N_J, .nload N_V N_ADDR2] baseI
          have hqA_nr : qA.natReg =
              Function.update (Function.update st'.natReg N_ADDR2 (2 * n + 64 + (m - (jrem + 1))))
                N_V v_val := by
            have hne : 2 * n + 64 + (m - (jrem + 1)) ≠ N_ADDR2 := by dsimp [N_ADDR2]; omega
            simp [qA, baseI, execStraight, advance, hbe'.hActBase, hJ2, Function.update_of_ne hne,
              hhi2 (2 * n + 64 + (m - (jrem + 1))) (by omega), v_val]
          let qB := execStraight w oracle limit (evalWeight isTour R_VAL N_U N_V) qA
          have hqB := execStraight_evalWeight isTour R_VAL N_U N_V (by decide) w oracle limit qA
            (by rw [hqA_nr]; simp [hbe'.hZero])
          rcases hqB with ⟨hqB_nr, hqB_q, hqB_val, hqB_rr⟩
          change qB.natReg = qA.natReg at hqB_nr
          change qB.query = qA.query at hqB_q
          change qB.realReg R_VAL = w_eff (qA.natReg N_U) (qA.natReg N_V) at hqB_val
          rw [show qA.natReg N_U = u_val by rw [hqA_nr]; simp [hU2],
              show qA.natReg N_V = v_val by rw [hqA_nr]; simp] at hqB_val
          let qC := execStraight w oracle limit (evalWeight isTour R_TMP3 N_ACURR N_V) qB
          have hqC := execStraight_evalWeight isTour R_TMP3 N_ACURR N_V (by decide) w oracle limit qB
            (by rw [hqB_nr, hqA_nr]; simp [hbe'.hZero])
          rcases hqC with ⟨hqC_nr, hqC_q, hqC_val, hqC_rr⟩
          change qC.natReg = qB.natReg at hqC_nr
          change qC.query = qB.query at hqC_q
          change qC.realReg R_TMP3 = w_eff (qB.natReg N_ACURR) (qB.natReg N_V) at hqC_val
          rw [show qB.natReg N_ACURR = a by rw [hqB_nr, hqA_nr]; simp [ha2],
              show qB.natReg N_V = v_val by rw [hqB_nr, hqA_nr]; simp] at hqC_val
          let qD := execStraight w oracle limit part1 baseI
          have hqD_eq : qD = execStraight w oracle limit [.rminus R_VAL R_VAL R_TMP2, .rminus R_VAL R_VAL R_TMP3] qC := by
            simp only [qD, part1, execStraight_append, qA, qB, qC]
          have hqD_nr : qD.natReg = qA.natReg := by rw [hqD_eq]; simp [execStraight, advance, hqC_nr, hqB_nr]
          have hqD_q : qD.query = st'.query := by rw [hqD_eq]; simp [execStraight, advance, hqC_q, hqB_q, qA, baseI]
          have hqD_val : qD.realReg R_VAL = w_eff u_val v_val - w_eff a u_val - w_eff a v_val := by
            have hqC_RVAL : qC.realReg R_VAL = w_eff u_val v_val := by
              rw [hqC_rr R_VAL (by decide) (by decide)]; exact hqB_val
            have hqC_RT2 : qC.realReg R_TMP2 = w_eff a u_val := by
              rw [hqC_rr R_TMP2 (by decide) (by decide), hqB_rr R_TMP2 (by decide) (by decide)]; exact hT2
            rw [hqD_eq]
            simp [execStraight, advance, hqC_RVAL, hqC_RT2, hqC_val]
          have hqD_rr_pres : ∀ r, r ≠ R_VAL → r ≠ R_TMP1 → r ≠ R_TMP3 → qD.realReg r = st'.realReg r := by
            intro r hr1 hr2 hr3
            rw [hqD_eq]
            simp only [execStraight, advance, Function.update_of_ne hr1]
            rw [hqC_rr r hr3 hr2, hqB_rr r hr1 hr2]
            rfl
          have hr_p1 : Reaches prog w oracle limit baseI part1.length qD :=
            reaches_straight part1 baseI hc_ib.seq_left hst_p1 rfl
          have hqD_pc : qD.pc = offI + part1.length := execStraight_pc part1 hst_p1 baseI
          -- Branch 1: if u = b then R_VAL := R_VAL + M
          have hc_if1 : Contains prog (offI + part1.length) (ifEqN N_U N_B [.rplus R_VAL R_VAL R_BIGM] []) := by
            simpa [offI, mainLoopSetup, pre, part1, Nat.add_assoc] using hc_ib.seq_right.seq_left
          have hqD_u : qD.natReg N_U = u_val := by rw [hqD_nr, hqA_nr]; simp [hU2]
          have hqD_b : qD.natReg N_B = b := by rw [hqD_nr, hqA_nr]; simp [hb2]
          have hqD_BM : qD.realReg R_BIGM = M := by rw [hqD_rr_pres R_BIGM (by decide) (by decide) (by decide)]; exact hBM2
          let qE := { (if qD.natReg N_U = qD.natReg N_B then
              execStraight w oracle limit [.rplus R_VAL R_VAL R_BIGM] qD
              else execStraight w oracle limit [] qD) with
            pc := offI + part1.length + (ifEqN N_U N_B [.rplus R_VAL R_VAL R_BIGM] []).length }
          have hr_if1 : Reaches prog w oracle limit qD 5 qE :=
            (reaches_ifEqN_straight hc_if1 (by intro c h; simp at h; subst h; rfl) (by intro c h; simp at h) hqD_pc).mono (by decide)
          have hqE_pc : qE.pc = offI + part1.length + (ifEqN N_U N_B [.rplus R_VAL R_VAL R_BIGM] []).length := rfl
          have hqE_nr : qE.natReg = qD.natReg := by
            by_cases h : qD.natReg N_U = qD.natReg N_B <;> simp [qE, h, execStraight, advance]
          have hqE_q : qE.query = qD.query := by
            by_cases h : qD.natReg N_U = qD.natReg N_B <;> simp [qE, h, execStraight, advance]
          have hqE_val : qE.realReg R_VAL = qD.realReg R_VAL + (if u_val = b then M else 0) := by
            by_cases hub : u_val = b
            · have heq : qD.natReg N_U = qD.natReg N_B := by rw [hqD_u, hqD_b, hub]
              simp [qE, heq, hub, execStraight, advance, hqD_BM]
            · have hne : qD.natReg N_U ≠ qD.natReg N_B := by rw [hqD_u, hqD_b]; exact hub
              simp [qE, hne, hub, execStraight]
          have hqE_rr : ∀ r, r ≠ R_VAL → qE.realReg r = qD.realReg r := by
            intro r hr
            by_cases h : qD.natReg N_U = qD.natReg N_B <;>
              simp [qE, h, execStraight, advance, Function.update_of_ne hr]
          -- Branch 2: if v = b then R_VAL := R_VAL + M
          let offIf2 := offI + part1.length + (ifEqN N_U N_B [.rplus R_VAL R_VAL R_BIGM] []).length
          have hc_if2 : Contains prog offIf2 (ifEqN N_V N_B [.rplus R_VAL R_VAL R_BIGM] []) := by
            simpa [offIf2, offI, mainLoopSetup, pre, part1, Nat.add_assoc] using hc_ib.seq_right.seq_right.seq_left
          have hqE_v : qE.natReg N_V = v_val := by rw [hqE_nr, hqD_nr, hqA_nr]; simp
          have hqE_b : qE.natReg N_B = b := by rw [hqE_nr, hqD_b]
          have hqE_BM : qE.realReg R_BIGM = M := by rw [hqE_rr R_BIGM (by decide)]; exact hqD_BM
          let qF := { (if qE.natReg N_V = qE.natReg N_B then
              execStraight w oracle limit [.rplus R_VAL R_VAL R_BIGM] qE
              else execStraight w oracle limit [] qE) with
            pc := offIf2 + (ifEqN N_V N_B [.rplus R_VAL R_VAL R_BIGM] []).length }
          have hr_if2 : Reaches prog w oracle limit qE 5 qF :=
            (reaches_ifEqN_straight hc_if2 (by intro c h; simp at h; subst h; rfl) (by intro c h; simp at h) hqE_pc).mono (by decide)
          have hqF_pc : qF.pc = offIf2 + (ifEqN N_V N_B [.rplus R_VAL R_VAL R_BIGM] []).length := rfl
          have hqF_nr : qF.natReg = qD.natReg := by
            by_cases h : qE.natReg N_V = qE.natReg N_B
            · simp only [qF, h, ite_true, execStraight, advance]; exact hqE_nr
            · simp only [qF, h, ite_false, execStraight]; exact hqE_nr
          have hqF_q : qF.query = qD.query := by
            by_cases h : qE.natReg N_V = qE.natReg N_B
            · simp only [qF, h, ite_true, execStraight, advance]; exact hqE_q
            · simp only [qF, h, ite_false, execStraight]; exact hqE_q
          have hqF_val : qF.realReg R_VAL = qE.realReg R_VAL + (if v_val = b then M else 0) := by
            by_cases hvb : v_val = b
            · have heq : qE.natReg N_V = qE.natReg N_B := by rw [hqE_v, hqE_b, hvb]
              simp [qF, heq, hvb, execStraight, advance, hqE_BM]
            · have hne : qE.natReg N_V ≠ qE.natReg N_B := by rw [hqE_v, hqE_b]; exact hvb
              simp [qF, hne, hvb, execStraight]
          have hqF_rr : ∀ r, r ≠ R_VAL → qF.realReg r = qD.realReg r := by
            intro r hr
            by_cases h : qE.natReg N_V = qE.natReg N_B <;>
              simp [qF, h, execStraight, advance, Function.update_of_ne hr, hqE_rr r hr]
          -- Tail: queryEntry + j++
          let tail : List Instruction := [.queryEntry N_I N_J R_VAL, .nplus N_J N_J N_ONE]
          have hst_tail : ∀ c ∈ tail, isStraightInstr c = true := by
            intro c h; simp [tail] at h; rcases h with rfl | rfl <;> rfl
          have hc_tail : Contains prog (offIf2 + (ifEqN N_V N_B [.rplus R_VAL R_VAL R_BIGM] []).length) tail := by
            simpa [offIf2, offI, mainLoopSetup, pre, part1, tail, Nat.add_assoc] using hc_ib.seq_right.seq_right.seq_right
          let st2 := execStraight w oracle limit tail qF
          have hr_tail : Reaches prog w oracle limit qF 2 st2 :=
            reaches_straight tail qF hc_tail hst_tail hqF_pc
          have hval_shifted : qF.realReg R_VAL = shifted w_eff (pin w_eff a b M) u_val v_val := by
            rw [hqF_val, hqE_val, hqD_val]
            simp only [shifted, pin]
            ring
          have hst2_nr : st2.natReg = Function.update qA.natReg N_J (m - jrem) := by
            simp only [st2, tail, execStraight, advance, hqF_nr, hqD_nr, hqA_nr,
              Function.update_of_ne (show N_J ≠ N_V by decide),
              Function.update_of_ne (show N_J ≠ N_ADDR2 by decide),
              Function.update_of_ne (show N_ONE ≠ N_V by decide),
              Function.update_of_ne (show N_ONE ≠ N_ADDR2 by decide),
              hJ2, hbe'.hOne]
            congr 1; omega
          have hst2_rr_pres : ∀ r, r ≠ R_VAL → r ≠ R_TMP1 → r ≠ R_TMP3 → st2.realReg r = st'.realReg r := by
            intro r hr1 hr2 hr3
            change qF.realReg r = st'.realReg r
            rw [hqF_rr r hr1, hqD_rr_pres r hr1 hr2 hr3]
          have hst2_q : st2.query = Function.update st'.query (m - (k + 1), m - (jrem + 1))
              (shifted w_eff (pin w_eff a b M) u_val v_val) := by
            simp only [st2, tail, execStraight, advance, hqF_q, hqD_q, hqF_nr, hqD_nr, hqA_nr,
              Function.update_of_ne (show N_I ≠ N_V by decide),
              Function.update_of_ne (show N_I ≠ N_ADDR2 by decide),
              Function.update_of_ne (show N_J ≠ N_V by decide),
              Function.update_of_ne (show N_J ≠ N_ADDR2 by decide),
              hI2, hJ2, hval_shifted]
          refine ⟨st2, (((hr_p1.trans hr_if1).trans hr_if2).trans hr_tail).mono (by omega), ?_, ?_⟩
          · rw [execStraight_pc tail hst_tail, hqF_pc]
            simp [mainQueryInnerBody, mainLoopSetup, pre, offI, offIf2, part1, tail, Nat.add_assoc]
          · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · constructor
              · rw [hst2_nr, hqA_nr]; simp [hbe'.hN]
              · rw [hst2_nr, hqA_nr]; simp [hbe'.hOne]
              · rw [hst2_nr, hqA_nr]; simp [hbe'.hZero]
              · rw [hst2_nr, hqA_nr]; simp [hbe'.hTwo]
              · rw [hst2_nr, hqA_nr]; simp [hbe'.hThree]
              · rw [hst2_nr, hqA_nr]; simp [hbe'.hOutBase]
              · rw [hst2_nr, hqA_nr]; simp [hbe'.hActBase]
              · rw [hst2_rr_pres R_ONE (by decide) (by decide) (by decide)]; exact hbe'.hROne
              · rw [hst2_rr_pres R_SIX (by decide) (by decide) (by decide)]; exact hbe'.hRSix
              · rw [hst2_rr_pres R_THREE (by decide) (by decide) (by decide)]; exact hbe'.hRThree
            · rw [hst2_rr_pres R_W (by decide) (by decide) (by decide)]; exact hW2
            · rw [hst2_nr, hqA_nr]; simp [hM2]
            · rw [hst2_rr_pres R_M_REAL (by decide) (by decide) (by decide)]; exact hMR2
            · rw [hst2_nr, hqA_nr]; simp [hOI2]
            · rw [hst2_nr, hqA_nr]; simp [ha2]
            · rw [hst2_nr, hqA_nr]; simp [hb2]
            · rw [hst2_rr_pres R_BIGM (by decide) (by decide) (by decide)]; exact hBM2
            · rw [hst2_nr, hqA_nr]; simp [hLim2]
            · rw [hst2_nr, hqA_nr]; simp [hI2]
            · rw [hst2_nr, hqA_nr]; simp [hU2]
            · rw [hst2_rr_pres R_TMP2 (by decide) (by decide) (by decide)]; exact hT2
            · rw [hst2_nr, Function.update_self]
            · intro x hx
              rw [hst2_nr, hqA_nr, Function.update_of_ne (by dsimp [N_J]; omega),
                  Function.update_of_ne (by dsimp [N_V]; omega),
                  Function.update_of_ne (by dsimp [N_ADDR2]; omega)]
              exact hhi2 x hx
            · intro i hi j hj
              rw [hst2_q, Function.update_of_ne]
              · exact hq1 i hi j hj
              · intro heq; injection heq with h1 _; omega
            · intro j hj
              rw [hst2_q]
              by_cases heq : j = m - (jrem + 1)
              · subst heq; simp [v_val]
              · rw [Function.update_of_ne]
                · exact hq2 j (by omega)
                · intro hpair; injection hpair with _ h2; exact heq h2)
        m st1 hinner_init hst1pc
      obtain ⟨st_in, hr_in, hpc_in, hinv_in⟩ := hinner
      rcases hinv_in with ⟨_, hbe_in, hW_in, hM_in, hMR_in, hOI_in, ha_in, hb_in, hBM_in, hLim_in, hI_in, _, _, _, hhi_in, hq1_in, hq2_in⟩
      dsimp only at hW_in hM_in hMR_in hOI_in ha_in hb_in hBM_in hLim_in hI_in hhi_in hq1_in hq2_in
      have hbe_in' := hbe_in.of_with_pc
      let incI : List Instruction := [.nplus N_I N_I N_ONE]
      have hst_incI : ∀ c ∈ incI, isStraightInstr c = true := by
        intro c h; simp [incI] at h; subst h; rfl
      have hc_incI : Contains prog (off + 6 + 1 + pre.length + (whileLeN N_J N_LIM (mainQueryInnerBody isTour)).length) incI := by
        simpa [mainLoopSetup, pre, Nat.add_assoc] using hc_ob.seq_right.seq_right
      let st_end := execStraight w oracle limit incI st_in
      have hr_incI : Reaches prog w oracle limit st_in 1 st_end :=
        reaches_straight incI st_in hc_incI hst_incI (by simpa [mainLoopSetup, pre, Nat.add_assoc] using hpc_in)
      refine ⟨st_end, ((hr_pre.trans hr_in).trans hr_incI).mono (by omega), ?_, ?_⟩
      · rw [execStraight_pc incI hst_incI, hpc_in]
        simp [mainQueryOuterBody, incI, Nat.add_assoc]
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor <;> simp [st_end, incI, execStraight, advance, Function.update,
            hbe_in'.hN, hbe_in'.hOne, hbe_in'.hZero, hbe_in'.hTwo, hbe_in'.hThree,
            hbe_in'.hOutBase, hbe_in'.hActBase, hbe_in'.hROne, hbe_in'.hRSix, hbe_in'.hRThree]
        · simpa [st_end, incI, execStraight, advance] using hW_in
        · simp [st_end, incI, execStraight, advance, Function.update, hM_in]
        · simpa [st_end, incI, execStraight, advance] using hMR_in
        · simp [st_end, incI, execStraight, advance, Function.update, hOI_in]
        · simp [st_end, incI, execStraight, advance, Function.update, ha_in]
        · simp [st_end, incI, execStraight, advance, Function.update, hb_in]
        · simpa [st_end, incI, execStraight, advance] using hBM_in
        · simp [st_end, incI, execStraight, advance, Function.update, hLim_in]
        · simp [st_end, incI, execStraight, advance, Function.update, hI_in, hbe_in'.hOne]; omega
        · intro x hx
          have hne : x ≠ N_I := by dsimp [N_I]; omega
          simp only [st_end, incI, execStraight, advance, Function.update_of_ne hne]
          exact hhi_in x hx
        · intro i hi j hj
          simp only [st_end, incI, execStraight, advance]
          by_cases heq : i = m - (k + 1)
          · subst heq; exact hq2_in j (by omega)
          · exact hq1_in i (by omega) j hj)
    m s1 hinv_init hs1pc
  obtain ⟨s2, hr_out, hs2pc, hinv2⟩ := houter
  rcases hinv2 with ⟨_, hbe2, hW2, hM2, hMR2, hOI2, ha2, hb2, _, _, _, hhi2, hq2⟩
  dsimp only at hW2 hM2 hMR2 hOI2 ha2 hb2 hhi2 hq2
  refine ⟨s2, (hr1.trans hr_out).mono ?_, ?_, hbe2.of_with_pc, hW2, hM2, hMR2, hOI2, ha2, hb2, hhi2,
    fun i hi j hj => hq2 i (by omega) j hj⟩
  · have hsq : m * (28 * m + 12 + 2) ≤ 30 * n * n + 20 * n := by nlinarith only [hmn]
    omega
  · rw [hs2pc]; simp [mainLoopSetup, Nat.add_assoc]

lemma spec_mainLoop {prog off isTour n w oracle limit W_eff}
    (hc : Contains prog off (mainLoopProg isTour))
    (hstep : endpointStep) (horacle : validEndpoints oracle)
    (hU : 3 ≤ uLen isTour n) (hlim : uLen isTour n ≤ limit)
    (hW_nonneg : 0 ≤ W_eff) (hW_bound : ∀ x y, |wEff isTour (undirected w) x y| ≤ W_eff)
    (k0 : ℕ) (s : Registers) (hpc : s.pc = off)
    (hinv0 : MainInv isTour n w W_eff k0 s) :
    ∃ s', Reaches prog w oracle limit s (n * (30 * n * n + 20 * n + 48) + 1) s' ∧
      s'.pc = off + (mainLoopProg isTour).length ∧
      MainInv isTour n w W_eff 0 s' := by
  let Ulen := uLen isTour n
  let w_eff := wEff isTour (undirected w)
  have hU_le_n : Ulen ≤ n := by cases isTour <;> dsimp [Ulen, uLen] <;> omega
  have hloop := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc
    (MainInv isTour n w W_eff) (30 * n * n + 20 * n + 46)
    (fun st h => by rcases h with ⟨_, hbe, _, _, hM, _, _, _, _, _, _⟩; rw [hbe.hThree, hM]; omega)
    (fun k st hinv _ => by
      rcases hinv with ⟨hm_le, hbe, hW', h0, hM, hMR, hOI, hPlast, hPA, hbA, q₀, hq₀_perm, hq₀_fin, hq₀_opt⟩
      let m := k + 1 + 2
      let pLen := Ulen - m
      let a := st.natReg N_ACURR
      let b := st.natReg N_B
      let P := readSlice st.natReg (n + 64 + startOut isTour) pLen
      let A := readSlice st.natReg (2 * n + 64) m
      have hm_ge3 : 3 ≤ m := by omega
      have hm_le_n : m ≤ n := by omega
      refine ⟨by rw [hbe.hThree, hM]; omega, ?_⟩
      have hc_mb := hc.whileLeN_body
      -- Step 1: fill query with pin-shifted weights
      let baseM := {st with pc := off + 1}
      have hc_fill : Contains prog (off + 1) (seq mainLoopSetup (whileLeN N_I N_LIM (mainQueryOuterBody isTour))) := by
        have h1 := hc_mb.seq_left
        have h2 := hc_mb.seq_right.seq_left
        intro i hi
        simp only [seq, List.length_append, shiftProg, List.length_map] at hi
        by_cases hlt : i < mainLoopSetup.length
        · simp only [seq, List.getElem_append_left hlt]
          exact h1 i hlt
        · have hi2 : i - mainLoopSetup.length < (whileLeN N_I N_LIM (mainQueryOuterBody isTour)).length := by omega
          simp only [seq, List.getElem_append_right (by omega : mainLoopSetup.length ≤ i),
            shiftProg, List.getElem_map]
          have hget := h2 (i - mainLoopSetup.length) hi2
          rw [show off + 1 + mainLoopSetup.length + (i - mainLoopSetup.length) = off + 1 + i by omega] at hget
          rw [hget, shiftInstr_add]
      have hbe_baseM : BaseEnv n baseM :=
        ⟨hbe.hN, hbe.hOne, hbe.hZero, hbe.hTwo, hbe.hThree, hbe.hOutBase, hbe.hActBase,
         hbe.hROne, hbe.hRSix, hbe.hRThree⟩
      have hfill := spec_mainQueryFill (w := w) (oracle := oracle) (limit := limit)
        hc_fill hm_ge3 hm_le_n baseM rfl hbe_baseM hW' hM hMR rfl rfl
      obtain ⟨s1, hr1, hs1pc, hbe1, hW1, hM1, hMR1, hOI1, ha1, hb1, hhi1, hq1⟩ := hfill
      let M := (6 * (m : ℝ) + 1) * (W_eff + 1)
      -- Step 2: mainLoopAskAndLoad
      let off2 := off + 1 + (seq mainLoopSetup (whileLeN N_I N_LIM (mainQueryOuterBody isTour))).length
      have hc_ask : Contains prog off2 mainLoopAskAndLoad := by
        simpa [off2, seq, List.length_append, Nat.add_assoc] using hc_mb.seq_right.seq_right.seq_left
      have hst_ask : ∀ c ∈ mainLoopAskAndLoad, isStraightInstr c = true := by
        intro c h; simp [mainLoopAskAndLoad] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
      let s2 := execStraight w oracle limit mainLoopAskAndLoad s1
      have hr2 : Reaches prog w oracle limit s1 5 s2 :=
        reaches_straight mainLoopAskAndLoad s1 hc_ask hst_ask hs1pc
      have hs2pc : s2.pc = off2 + 5 := by rw [execStraight_pc mainLoopAskAndLoad hst_ask, hs1pc]; rfl
      -- Apply oracle_pullback + endpointStep!
      let pq := oracle m (fun i j => s1.query (i, j))
      let p := pq.1
      let q := pq.2
      have hA_len : A.length = m := readSlice_length _ _ _
      have hA_nodup : A.Nodup := by
        have hPA_nd : (P ++ A).Nodup := hPA.nodup_iff.mpr (uVerts_nodup isTour n)
        exact (List.nodup_append.mp hPA_nd).2.1
      have hq_match : ∀ i < A.length, ∀ j < A.length,
          undirected (fun i j => s1.query (i, j)) i j =
            shifted w_eff (pin w_eff a b M) (A.getD i 0) (A.getD j 0) := by
        intro i hi j hj
        have hi' : i < m := by rwa [hA_len] at hi
        have hj' : j < m := by rwa [hA_len] at hj
        simp only [undirected]
        rcases le_total i j with hle | hle
        · rw [min_eq_left hle, max_eq_right hle, hq1 i hi' j hj',
              readSlice_getD _ _ _ i hi', readSlice_getD _ _ _ j hj']
        · rw [min_eq_right hle, max_eq_left hle, hq1 j hj' i hi',
              readSlice_getD _ _ _ i hi', readSlice_getD _ _ _ j hj']
          simp only [shifted]
          rw [wEff_symm isTour (undirected w) (undirected_symm w)]
          ring
      have hpull := oracle_pullback horacle A hA_nodup (by omega)
        (fun i j => s1.query (i, j)) (shifted w_eff (pin w_eff a b M)) hq_match
      simp only [hA_len] at hpull
      rcases hpull with ⟨hp_lt, hq_lt, r, hr_s, hr_f, hr_min⟩
      have hstep_res := hstep A w_eff a b W_eff hA_nodup hW_nonneg hW_bound
        q₀ hq₀_perm (Or.inr hq₀_fin) r (by simpa [M, hA_len] using hr_min)
      rcases hstep_res with ⟨hr_ends, hr_comp⟩
      let u := st.natReg (2 * n + 64 + p)
      let v := st.natReg (2 * n + 64 + q)
      have hu_eq : A.getD p 0 = u := readSlice_getD _ _ _ p hp_lt
      have hv_eq : A.getD q 0 = v := readSlice_getD _ _ _ q hq_lt
      have hr_s' : r.start = u := by rw [hr_s, hu_eq]
      have hr_f' : r.finish = v := by rw [hr_f, hv_eq]
      have hs2_nr : s2.natReg =
          Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update s1.natReg N_P p) N_Q q)
            N_ADDR1 (2 * n + 64 + p)) N_U u) N_ADDR2 (2 * n + 64 + q)) N_V v := by
        have hmlim : m ≤ limit := by omega
        have hgt : ∀ r < 64, r ≠ 2 * n + 64 + p ∧ r ≠ 2 * n + 64 + q := fun r hr => by omega
        simp [s2, mainLoopAskAndLoad, execStraight, advance, hM1, hmlim, hbe1.hActBase,
          p, q, pq, u, v, baseM,
          Function.update_of_ne (hgt N_ADDR1 (by decide)).1.symm,
          Function.update_of_ne (hgt N_Q (by decide)).1.symm,
          Function.update_of_ne (hgt N_P (by decide)).1.symm,
          Function.update_of_ne (hgt N_ADDR2 (by decide)).2.symm,
          Function.update_of_ne (hgt N_U (by decide)).2.symm,
          Function.update_of_ne (hgt N_ADDR1 (by decide)).2.symm,
          Function.update_of_ne (hgt N_Q (by decide)).2.symm,
          Function.update_of_ne (hgt N_P (by decide)).2.symm,
          hhi1 (2 * n + 64 + p) (by omega), hhi1 (2 * n + 64 + q) (by omega)]
      have hs2_rr : s2.realReg = s1.realReg := rfl
      -- Step 3: ifEqN N_U N_B to pick (anext, del)
      let ifProg := ifEqN N_U N_B
        [.nplus N_ANEXT N_V N_ZERO, .nplus N_DEL N_Q N_ZERO]
        [.nplus N_ANEXT N_U N_ZERO, .nplus N_DEL N_P N_ZERO]
      have hc_if : Contains prog (off2 + 5) ifProg := by
        simpa [off2, seq, List.length_append, Nat.add_assoc, mainLoopAskAndLoad] using
          hc_mb.seq_right.seq_right.seq_right.seq_left
      let anext := if u = b then v else u
      let del := if u = b then q else p
      have hs2_u : s2.natReg N_U = u := by rw [hs2_nr]; simp
      have hs2_v : s2.natReg N_V = v := by rw [hs2_nr]; simp
      have hs2_p : s2.natReg N_P = p := by rw [hs2_nr]; simp
      have hs2_q : s2.natReg N_Q = q := by rw [hs2_nr]; simp
      have hs2_b : s2.natReg N_B = b := by rw [hs2_nr]; simp [hb1, baseM, b]
      have hs2_z : s2.natReg N_ZERO = 0 := by rw [hs2_nr]; simp [hbe1.hZero]
      let s3 := { (if s2.natReg N_U = s2.natReg N_B then
          execStraight w oracle limit [.nplus N_ANEXT N_V N_ZERO, .nplus N_DEL N_Q N_ZERO] s2
          else execStraight w oracle limit [.nplus N_ANEXT N_U N_ZERO, .nplus N_DEL N_P N_ZERO] s2) with
        pc := off2 + 5 + ifProg.length }
      have hr3 : Reaches prog w oracle limit s2 6 s3 :=
        (reaches_ifEqN_straight hc_if
          (by intro c h; simp at h; rcases h with rfl | rfl <;> rfl)
          (by intro c h; simp at h; rcases h with rfl | rfl <;> rfl) hs2pc).mono (by decide)
      have hs3pc : s3.pc = off2 + 5 + ifProg.length := rfl
      have hs3_nr : s3.natReg = Function.update (Function.update s2.natReg N_ANEXT anext) N_DEL del := by
        by_cases hub : u = b
        · have heq : s2.natReg N_U = s2.natReg N_B := by rw [hs2_u, hs2_b, hub]
          simp only [s3, heq, ite_true]
          simp [hub, anext, del, execStraight, advance, hs2_v, hs2_q, hs2_z]
        · have hne : s2.natReg N_U ≠ s2.natReg N_B := by rw [hs2_u, hs2_b]; exact hub
          simp only [s3, hne, ite_false]
          simp [hub, anext, del, execStraight, advance, hs2_u, hs2_p, hs2_z]
      have hs3_rr : s3.realReg = s1.realReg := by
        by_cases h : s2.natReg N_U = s2.natReg N_B <;> simp [s3, h, execStraight, advance, hs2_rr]
      -- Step 4: mainLoopUpdate
      have hc_upd : Contains prog (off2 + 5 + ifProg.length) mainLoopUpdate := by
        simpa [off2, seq, List.length_append, Nat.add_assoc, mainLoopAskAndLoad, ifProg] using
          hc_mb.seq_right.seq_right.seq_right.seq_right
      have hst_upd : ∀ c ∈ mainLoopUpdate, isStraightInstr c = true := by
        intro c h; simp [mainLoopUpdate] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      let s4 := execStraight w oracle limit mainLoopUpdate s3
      have hr4 : Reaches prog w oracle limit s3 10 s4 :=
        reaches_straight mainLoopUpdate s3 hc_upd hst_upd hs3pc
      -- Compute s4.natReg and s4.realReg in two crisp chunks!
      have hdel_lt : del < m := by
        by_cases h : u = b
        · simp only [del, h, ite_true]; exact hq_lt
        · simp only [del, h, ite_false]; exact hp_lt
      have hanext_eq : A.getD del 0 = anext := by
        by_cases h : u = b
        · simp only [anext, del, h, ite_true]; exact hv_eq
        · simp only [anext, del, h, ite_false]; exact hu_eq
      let t1 := execStraight w oracle limit
        [.nplus N_ADDR1 N_OUT_BASE N_OUT_IDX, .nstore N_ADDR1 N_ANEXT,
         .nplus N_OUT_IDX N_OUT_IDX N_ONE, .nplus N_ACURR N_ANEXT N_ZERO,
         .nminus N_M N_M N_ONE, .rminus R_M_REAL R_M_REAL R_ONE] s3
      have hne_out : ∀ r < 64, r ≠ n + 64 + (startOut isTour + pLen) := fun r hr => by omega
      have ht1_nr : t1.natReg =
          Function.update (Function.update (Function.update (Function.update (Function.update s3.natReg
            N_ADDR1 (n + 64 + (startOut isTour + pLen)))
            (n + 64 + (startOut isTour + pLen)) anext)
            N_OUT_IDX (startOut isTour + pLen + 1))
            N_ACURR anext) N_M (m - 1) := by
        have hs3_ob : s3.natReg N_OUT_BASE = n + 64 := by rw [hs3_nr, hs2_nr]; simp [hbe1.hOutBase]
        have hs3_oi : s3.natReg N_OUT_IDX = startOut isTour + pLen := by rw [hs3_nr, hs2_nr]; simp [hOI1, baseM, hOI, pLen, m, Ulen]
        have hs3_one : s3.natReg N_ONE = 1 := by rw [hs3_nr, hs2_nr]; simp [hbe1.hOne]
        have hs3_z' : s3.natReg N_ZERO = 0 := by rw [hs3_nr]; simp [hs2_z]
        have hs3_m : s3.natReg N_M = m := by rw [hs3_nr, hs2_nr]; simp [hM1]
        have hs3_an : s3.natReg N_ANEXT = anext := by rw [hs3_nr]; simp
        simp [t1, execStraight, advance, hs3_ob, hs3_oi, hs3_one, hs3_z', hs3_m, hs3_an,
          hne_out N_OUT_IDX (by decide), hne_out N_ONE (by decide), hne_out N_ANEXT (by decide),
          hne_out N_ZERO (by decide), hne_out N_M (by decide)]
      have ht1_rr : t1.realReg = Function.update s1.realReg R_M_REAL ((m - 1 : ℕ) : ℝ) := by
        have hcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
        simp [t1, execStraight, advance, hs3_rr, hMR1, hbe1.hROne, hcast]
      have hs4_eq : s4 = execStraight w oracle limit
        [.nplus N_ADDR2 N_ACT_BASE N_M, .nload N_TMP1 N_ADDR2,
         .nplus N_ADDR1 N_ACT_BASE N_DEL, .nstore N_ADDR1 N_TMP1] t1 := rfl
      have hlast_eq : t1.natReg (2 * n + 64 + (m - 1)) = st.natReg (2 * n + 64 + (m - 1)) := by
        have hne_o : 2 * n + 64 + (m - 1) ≠ n + 64 + (startOut isTour + pLen) := by
          cases isTour <;> dsimp [startOut, pLen, Ulen, uLen] <;> omega
        rw [ht1_nr, Function.update_of_ne (by dsimp [N_M]; omega),
            Function.update_of_ne (by dsimp [N_ACURR]; omega),
            Function.update_of_ne (by dsimp [N_OUT_IDX]; omega),
            Function.update_of_ne hne_o,
            Function.update_of_ne (by dsimp [N_ADDR1]; omega),
            hs3_nr, Function.update_of_ne (by dsimp [N_DEL]; omega),
            Function.update_of_ne (by dsimp [N_ANEXT]; omega),
            hs2_nr, Function.update_of_ne (by dsimp [N_V]; omega),
            Function.update_of_ne (by dsimp [N_ADDR2]; omega),
            Function.update_of_ne (by dsimp [N_U]; omega),
            Function.update_of_ne (by dsimp [N_ADDR1]; omega),
            Function.update_of_ne (by dsimp [N_Q]; omega),
            Function.update_of_ne (by dsimp [N_P]; omega),
            hhi1 (2 * n + 64 + (m - 1)) (by omega)]
      have ht1_ab : t1.natReg N_ACT_BASE = 2 * n + 64 := by
        rw [ht1_nr, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (hne_out N_ACT_BASE (by decide)),
            Function.update_of_ne (by decide), hs3_nr, hs2_nr]
        simp [hbe1.hActBase]
      have ht1_del : t1.natReg N_DEL = del := by
        rw [ht1_nr, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (hne_out N_DEL (by decide)),
            Function.update_of_ne (by decide), hs3_nr]
        simp
      have hs4_nr : s4.natReg =
          Function.update (Function.update (Function.update (Function.update t1.natReg
            N_ADDR2 (2 * n + 64 + (m - 1))) N_TMP1 (st.natReg (2 * n + 64 + (m - 1))))
            N_ADDR1 (2 * n + 64 + del)) (2 * n + 64 + del) (st.natReg (2 * n + 64 + (m - 1))) := by
        have hne_last : 2 * n + 64 + (m - 1) ≠ N_ADDR2 := by dsimp [N_ADDR2]; omega
        rw [hs4_eq]
        simp [execStraight, advance, ht1_ab, ht1_del,
          show t1.natReg N_M = m - 1 by rw [ht1_nr]; simp,
          Function.update_of_ne hne_last, hlast_eq]
      have hs4_rr : s4.realReg = Function.update s1.realReg R_M_REAL ((m - 1 : ℕ) : ℝ) := by
        rw [hs4_eq]; exact ht1_rr
      -- Combinatorial step: orient r into r' with r'.start = anext, r'.finish = b
      have hr'_ex : ∃ r' : Route ℕ, r'.vertices.Perm A ∧ r'.start = anext ∧ r'.finish = b ∧
          completion w_eff a r' ≤ completion w_eff a q₀ := by
        by_cases hub : u = b
        · refine ⟨routeReverse r, (routeReverse_vertices_perm r).trans hr_min.1,
            by simp [routeReverse, hr_f', anext, hub],
            by simp [routeReverse, hr_s', hub], ?_⟩
          rw [routeReverse_completion w_eff (wEff_symm isTour (undirected w) (undirected_symm w)) a r]
          exact hr_comp q₀ hq₀_perm (Or.inr hq₀_fin)
        · have hrf_b : r.finish = b := by
            rcases hr_ends with hs | hf
            · exact absurd (hr_s'.symm.trans hs) hub
            · exact hf
          exact ⟨r, hr_min.1, by simp [hr_s', anext, hub], hrf_b, hr_comp q₀ hq₀_perm (Or.inr hq₀_fin)⟩
      obtain ⟨r', hr'_perm, hr'_s, hr'_f, hr'_comp⟩ := hr'_ex
      have hanext_ne_b : anext ≠ b := by
        have hnd : r'.vertices.Nodup := hr'_perm.nodup_iff.mpr hA_nodup
        simp only [Route.vertices, List.nodup_cons, List.mem_append, List.mem_singleton] at hnd
        intro heq; apply hnd.1; right; rw [hr'_s, hr'_f, heq]
      have hanext_mem : anext ∈ A := by
        rw [← hanext_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA_len]; exact hdel_lt)]
        exact List.getElem_mem _
      have hP'_eq : readSlice s4.natReg (n + 64 + startOut isTour) (Ulen - (k + 2)) = P ++ [anext] := by
        have hlen_eq : Ulen - (k + 2) = pLen + 1 := by omega
        rw [hlen_eq, readSlice_append_one]
        congr 1
        · apply readSlice_eq_of_eq
          intro i hi
          have hne_del : n + 64 + startOut isTour + i ≠ 2 * n + 64 + del := by
            cases isTour <;> dsimp [startOut, pLen, Ulen, uLen] at hi ⊢ <;> omega
          have hne_new : n + 64 + startOut isTour + i ≠ n + 64 + (startOut isTour + pLen) := by omega
          rw [hs4_nr, Function.update_of_ne hne_del, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              Function.update_of_ne (by dsimp [N_TMP1]; omega), Function.update_of_ne (by dsimp [N_ADDR2]; omega),
              ht1_nr, Function.update_of_ne (by dsimp [N_M]; omega),
              Function.update_of_ne (by dsimp [N_ACURR]; omega), Function.update_of_ne (by dsimp [N_OUT_IDX]; omega),
              Function.update_of_ne hne_new, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              hs3_nr, Function.update_of_ne (by dsimp [N_DEL]; omega),
              Function.update_of_ne (by dsimp [N_ANEXT]; omega),
              hs2_nr, Function.update_of_ne (by dsimp [N_V]; omega),
              Function.update_of_ne (by dsimp [N_ADDR2]; omega),
              Function.update_of_ne (by dsimp [N_U]; omega),
              Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              Function.update_of_ne (by dsimp [N_Q]; omega),
              Function.update_of_ne (by dsimp [N_P]; omega),
              hhi1 (n + 64 + startOut isTour + i) (by omega)]
        · congr 1
          have hne_del : n + 64 + startOut isTour + pLen ≠ 2 * n + 64 + del := by
            cases isTour <;> dsimp [startOut, pLen, Ulen, uLen] <;> omega
          have hadd : n + 64 + startOut isTour + pLen = n + 64 + (startOut isTour + pLen) := by omega
          rw [hs4_nr, Function.update_of_ne hne_del, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              Function.update_of_ne (by dsimp [N_TMP1]; omega), Function.update_of_ne (by dsimp [N_ADDR2]; omega),
              ht1_nr, Function.update_of_ne (by dsimp [N_M]; omega),
              Function.update_of_ne (by dsimp [N_ACURR]; omega), Function.update_of_ne (by dsimp [N_OUT_IDX]; omega),
              hadd, Function.update_self]
      have hA'_eq : readSlice s4.natReg (2 * n + 64) (k + 2) =
          (A.set del (A.getD (m - 1) 0)).take (m - 1) := by
        have hm1 : m - 1 = k + 2 := by omega
        have hm2 : m = k + 2 + 1 := by omega
        rw [hm1]
        change readSlice s4.natReg (2 * n + 64) (k + 2) =
          ((readSlice st.natReg (2 * n + 64) (k + 2 + 1)).set del
            ((readSlice st.natReg (2 * n + 64) (k + 2 + 1)).getD (k + 2) 0)).take (k + 2)
        rw [← readSlice_swap_delete st.natReg (2 * n + 64) (k + 2) del]
        apply readSlice_eq_of_eq
        intro i hi
        rw [hs4_nr]
        by_cases hid : i = del
        · subst hid; simp [hm1]
        · have hne1 : 2 * n + 64 + i ≠ 2 * n + 64 + del := by omega
          have hne_out2 : 2 * n + 64 + i ≠ n + 64 + (startOut isTour + pLen) := by
            cases isTour <;> dsimp [startOut, pLen, Ulen, uLen] <;> omega
          rw [Function.update_of_ne hne1, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              Function.update_of_ne (by dsimp [N_TMP1]; omega), Function.update_of_ne (by dsimp [N_ADDR2]; omega),
              ht1_nr, Function.update_of_ne (by dsimp [N_M]; omega),
              Function.update_of_ne (by dsimp [N_ACURR]; omega), Function.update_of_ne (by dsimp [N_OUT_IDX]; omega),
              Function.update_of_ne hne_out2, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              hs3_nr, Function.update_of_ne (by dsimp [N_DEL]; omega),
              Function.update_of_ne (by dsimp [N_ANEXT]; omega),
              hs2_nr, Function.update_of_ne (by dsimp [N_V]; omega),
              Function.update_of_ne (by dsimp [N_ADDR2]; omega),
              Function.update_of_ne (by dsimp [N_U]; omega),
              Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              Function.update_of_ne (by dsimp [N_Q]; omega),
              Function.update_of_ne (by dsimp [N_P]; omega),
              hhi1 (2 * n + 64 + i) (by omega), Function.update_of_ne hne1]
      have hA'_perm : (readSlice s4.natReg (2 * n + 64) (k + 2)).Perm (A.erase anext) := by
        rw [hA'_eq, ← hanext_eq]
        have := swap_delete_perm (A := A) (p := del) (by rw [hA_len]; exact hdel_lt)
        simpa [hA_len] using this
      have hpres : ∀ r < 64, r ≠ N_ADDR1 → r ≠ N_ADDR2 → r ≠ N_TMP1 → r ≠ N_M → r ≠ N_ACURR →
          r ≠ N_OUT_IDX → r ≠ N_DEL → r ≠ N_ANEXT → r ≠ N_V → r ≠ N_U → r ≠ N_Q → r ≠ N_P →
          s4.natReg r = s1.natReg r := by
        intro r hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
        rw [hs4_nr, Function.update_of_ne (by omega), Function.update_of_ne h1, Function.update_of_ne h3,
            Function.update_of_ne h2, ht1_nr, Function.update_of_ne h4, Function.update_of_ne h5,
            Function.update_of_ne h6, Function.update_of_ne (by omega), Function.update_of_ne h1,
            hs3_nr, Function.update_of_ne h7, Function.update_of_ne h8,
            hs2_nr, Function.update_of_ne h9, Function.update_of_ne h2, Function.update_of_ne h10,
            Function.update_of_ne h1, Function.update_of_ne h11, Function.update_of_ne h12]
      refine ⟨s4, (((hr1.trans hr2).trans hr3).trans hr4).mono (by omega), ?_, ?_⟩
      · rw [execStraight_pc mainLoopUpdate hst_upd, hs3pc]
        simp [mainLoopBody, off2, ifProg, seq, mainLoopAskAndLoad, mainLoopUpdate, Nat.add_assoc]
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · rw [hpres N_N (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe1.hN
          · rw [hpres N_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe1.hOne
          · rw [hpres N_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe1.hZero
          · rw [hpres N_TWO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe1.hTwo
          · rw [hpres N_THREE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe1.hThree
          · rw [hpres N_OUT_BASE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe1.hOutBase
          · rw [hpres N_ACT_BASE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe1.hActBase
          · rw [hs4_rr, Function.update_of_ne (by decide)]; exact hbe1.hROne
          · rw [hs4_rr, Function.update_of_ne (by decide)]; exact hbe1.hRSix
          · rw [hs4_rr, Function.update_of_ne (by decide)]; exact hbe1.hRThree
        · rw [hs4_rr, Function.update_of_ne (by decide)]; exact hW1
        · intro ht
          have hne_o : n + 64 ≠ n + 64 + (startOut isTour + pLen) := by simp [startOut, ht]
          have hne_d : n + 64 ≠ 2 * n + 64 + del := by omega
          rw [hs4_nr, Function.update_of_ne hne_d, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              Function.update_of_ne (by dsimp [N_TMP1]; omega), Function.update_of_ne (by dsimp [N_ADDR2]; omega),
              ht1_nr, Function.update_of_ne (by dsimp [N_M]; omega),
              Function.update_of_ne (by dsimp [N_ACURR]; omega), Function.update_of_ne (by dsimp [N_OUT_IDX]; omega),
              Function.update_of_ne hne_o, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              hs3_nr, Function.update_of_ne (by dsimp [N_DEL]; omega),
              Function.update_of_ne (by dsimp [N_ANEXT]; omega),
              hs2_nr, Function.update_of_ne (by dsimp [N_V]; omega),
              Function.update_of_ne (by dsimp [N_ADDR2]; omega),
              Function.update_of_ne (by dsimp [N_U]; omega),
              Function.update_of_ne (by dsimp [N_ADDR1]; omega),
              Function.update_of_ne (by dsimp [N_Q]; omega),
              Function.update_of_ne (by dsimp [N_P]; omega),
              hhi1 (n + 64) (by omega)]
          exact h0 ht
        · rw [hs4_nr, Function.update_of_ne (by dsimp [N_M]; omega),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), ht1_nr, Function.update_self]
          omega
        · rw [hs4_rr, Function.update_self]; rfl
        · rw [hs4_nr, Function.update_of_ne (by dsimp [N_OUT_IDX]; omega),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), ht1_nr, Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_self]
          omega
        · rw [hP'_eq, List.getLast?_append_of_ne_nil _ (by simp)]
          have hs4_ac : s4.natReg N_ACURR = anext := by
            rw [hs4_nr, Function.update_of_ne (by dsimp [N_ACURR]; omega),
                Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_of_ne (by decide), ht1_nr, Function.update_of_ne (by decide),
                Function.update_self]
          simp [hs4_ac]
        · rw [hP'_eq, List.append_assoc, List.singleton_append]
          have h1 : (anext :: readSlice s4.natReg (2 * n + 64) (k + 2)).Perm A :=
            (List.Perm.cons anext hA'_perm).trans (List.perm_cons_erase hanext_mem).symm
          exact (List.Perm.append_left P h1).trans hPA
        · have hs4_b : s4.natReg N_B = b := by
            rw [hpres N_B (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hb1
          rw [hs4_b]
          exact hA'_perm.mem_iff.mpr ((List.mem_erase_of_ne hanext_ne_b.symm).mpr hbA)
        · have hs4_b : s4.natReg N_B = b := by
            rw [hpres N_B (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hb1
          rw [hP'_eq, hs4_b]
          have hr'_mid_ne : r'.middle ≠ [] := by
            intro hnil
            have hlen := hr'_perm.length_eq
            simp [Route.vertices, hnil, hA_len] at hlen; omega
          cases hmid : r'.middle with
          | nil => exact absurd hmid hr'_mid_ne
          | cons x xs =>
            let q₁ : Route ℕ := ⟨x, xs, r'.finish⟩
            have hr'_verts : r'.vertices = anext :: q₁.vertices := by
              simp [Route.vertices, hr'_s, hmid, q₁]
            have hq₁_perm : q₁.vertices.Perm (readSlice s4.natReg (2 * n + 64) (k + 2)) := by
              have h1 : (anext :: q₁.vertices).Perm (anext :: A.erase anext) := by
                rw [← hr'_verts]
                exact hr'_perm.trans (List.perm_cons_erase hanext_mem)
              exact ((List.perm_cons anext).mp h1).trans hA'_perm.symm
            refine ⟨q₁, hq₁_perm, hr'_f, fun t ht => ?_⟩
            have hconcat : (P ++ [anext]) ++ q₁.vertices = P ++ r'.vertices := by
              rw [List.append_assoc, List.singleton_append, hr'_verts]
            rw [hconcat]
            have hc1 := pathCost_append_route w_eff P a b r' hPlast hr'_f
            have hc2 := pathCost_append_route w_eff P a b q₀ hPlast hq₀_fin
            have hstep_le : pathCost w_eff (P ++ r'.vertices) ≤ pathCost w_eff (P ++ q₀.vertices) := by
              rw [hc1, hc2]; linarith
            exact hstep_le.trans (hq₀_opt t ht))
    k0 s hinv0 hpc
  obtain ⟨s_end, hr_loop, hpc_end, hinv_end⟩ := hloop
  have hk0_le_n : k0 ≤ n := by
    have := hinv0.1
    omega
  have hbound : k0 * (30 * n * n + 20 * n + 46 + 2) + 1 ≤ n * (30 * n * n + 20 * n + 48) + 1 := by
    have h48 : 30 * n * n + 20 * n + 46 + 2 = 30 * n * n + 20 * n + 48 := by omega
    rw [h48]
    have := Nat.mul_le_mul_right (30 * n * n + 20 * n + 48) hk0_le_n
    omega
  refine ⟨s_end, hr_loop.mono hbound, hpc_end, ?_⟩
  rcases hinv_end with ⟨h1, hbe, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, hbe.of_with_pc, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

lemma spec_finishTwo {prog off isTour n w oracle limit W_eff}
    (hc : Contains prog off finishTwoProg)
    (hU : 3 ≤ uLen isTour n) (s : Registers) (hpc : s.pc = off)
    (hinv : MainInv isTour n w W_eff 0 s) :
    ∃ s', Reaches prog w oracle limit s 14 s' ∧
      s'.pc = off + finishTwoProg.length ∧
      BaseEnv n s' ∧
      (isTour = true → s'.natReg (n + 64) = 0) ∧
      (readSlice s'.natReg (n + 64 + startOut isTour) (uLen isTour n)).Perm (uVerts isTour n) ∧
      (∀ t, t.Perm (uVerts isTour n) →
        pathCost (wEff isTour (undirected w)) (readSlice s'.natReg (n + 64 + startOut isTour) (uLen isTour n)) ≤
          pathCost (wEff isTour (undirected w)) t) := by
  let Ulen := uLen isTour n
  let w_eff := wEff isTour (undirected w)
  have hU_le_n : Ulen ≤ n := by cases isTour <;> dsimp [Ulen, uLen] <;> omega
  rcases hinv with ⟨hm_le, hbe, hW, h0, hM, hMR, hOI, hPlast, hPA, hbA, q₀, hq₀_perm, hq₀_fin, hq₀_opt⟩
  let pLen := Ulen - 2
  let P := readSlice s.natReg (n + 64 + startOut isTour) pLen
  let A := readSlice s.natReg (2 * n + 64) 2
  let b := s.natReg N_B
  let u := s.natReg (2 * n + 64)
  let v := s.natReg (2 * n + 64 + 1)
  let anext := if u = b then v else u
  -- Part 1: load u = A[0], v = A[1]
  let part1 : List Instruction := [.nload N_U N_ACT_BASE, .nplus N_ADDR1 N_ACT_BASE N_ONE, .nload N_V N_ADDR1]
  have hst1 : ∀ c ∈ part1, isStraightInstr c = true := by
    intro c h; simp [part1] at h; rcases h with rfl | rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit part1 s
  have hr1 : Reaches prog w oracle limit s 3 s1 :=
    reaches_straight part1 s hc.seq_left hst1 hpc
  have hs1pc : s1.pc = off + 3 := by rw [execStraight_pc part1 hst1, hpc]; rfl
  have hs1_nr : s1.natReg =
      Function.update (Function.update (Function.update s.natReg N_U u)
        N_ADDR1 (2 * n + 64 + 1)) N_V v := by
    have hne1 : 2 * n + 64 + 1 ≠ N_ADDR1 := by dsimp [N_ADDR1]; omega
    have hne2 : 2 * n + 64 + 1 ≠ N_U := by dsimp [N_U]; omega
    simp [s1, part1, execStraight, advance, hbe.hActBase, hbe.hOne, u, v,
      Function.update_of_ne hne1, Function.update_of_ne hne2]
  -- Part 2: if u = b then anext := v else anext := u
  let ifProg := ifEqN N_U N_B [.nplus N_ANEXT N_V N_ZERO] [.nplus N_ANEXT N_U N_ZERO]
  have hc_if : Contains prog (off + 3) ifProg := hc.seq_right.seq_left
  let s2 := { (if s1.natReg N_U = s1.natReg N_B then
      execStraight w oracle limit [.nplus N_ANEXT N_V N_ZERO] s1
      else execStraight w oracle limit [.nplus N_ANEXT N_U N_ZERO] s1) with
    pc := off + 3 + ifProg.length }
  have hr2 : Reaches prog w oracle limit s1 5 s2 :=
    (reaches_ifEqN_straight hc_if
      (by intro c h; simp at h; subst h; rfl)
      (by intro c h; simp at h; subst h; rfl) hs1pc).mono (by decide)
  have hs2pc : s2.pc = off + 3 + ifProg.length := rfl
  have hs1_u : s1.natReg N_U = u := by rw [hs1_nr]; simp
  have hs1_v : s1.natReg N_V = v := by rw [hs1_nr]; simp
  have hs1_b : s1.natReg N_B = b := by rw [hs1_nr]; simp [b]
  have hs1_z : s1.natReg N_ZERO = 0 := by rw [hs1_nr]; simp [hbe.hZero]
  have hs2_nr : s2.natReg = Function.update s1.natReg N_ANEXT anext := by
    by_cases hub : u = b
    · have heq : s1.natReg N_U = s1.natReg N_B := by rw [hs1_u, hs1_b, hub]
      simp only [s2, heq, ite_true]
      simp [hub, anext, execStraight, advance, hs1_v, hs1_z]
    · have hne : s1.natReg N_U ≠ s1.natReg N_B := by rw [hs1_u, hs1_b]; exact hub
      simp only [s2, hne, ite_false]
      simp [hub, anext, execStraight, advance, hs1_u, hs1_z]
  have hs2_rr : s2.realReg = s.realReg := by
    by_cases h : s1.natReg N_U = s1.natReg N_B
    · simp only [s2, h, ite_true]; rfl
    · simp only [s2, h, ite_false]; rfl
  -- Part 3: write anext at out[startOut + pLen] and b at out[startOut + pLen + 1]
  let part3 : List Instruction :=
    [ .nplus N_ADDR1 N_OUT_BASE N_OUT_IDX,
      .nstore N_ADDR1 N_ANEXT,
      .nplus N_OUT_IDX N_OUT_IDX N_ONE,
      .nplus N_ADDR1 N_OUT_BASE N_OUT_IDX,
      .nstore N_ADDR1 N_B ]
  have hst3 : ∀ c ∈ part3, isStraightInstr c = true := by
    intro c h; simp [part3] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hc3 : Contains prog (off + 3 + ifProg.length) part3 := by
    simpa [part1, ifProg, Nat.add_assoc] using hc.seq_right.seq_right
  let s3 := execStraight w oracle limit part3 s2
  have hr3 : Reaches prog w oracle limit s2 5 s3 :=
    reaches_straight part3 s2 hc3 hst3 hs2pc
  have hne_out1 : ∀ r < 64, r ≠ n + 64 + (startOut isTour + pLen) := fun r hr => by omega
  have hne_out2 : ∀ r < 64, r ≠ n + 64 + (startOut isTour + pLen + 1) := fun r hr => by omega
  have hs2_ob : s2.natReg N_OUT_BASE = n + 64 := by rw [hs2_nr, hs1_nr]; simp [hbe.hOutBase]
  have hs2_oi : s2.natReg N_OUT_IDX = startOut isTour + pLen := by rw [hs2_nr, hs1_nr]; simp [hOI, pLen, Ulen]
  have hs2_one : s2.natReg N_ONE = 1 := by rw [hs2_nr, hs1_nr]; simp [hbe.hOne]
  have hs2_an : s2.natReg N_ANEXT = anext := by rw [hs2_nr]; simp
  have hs2_b : s2.natReg N_B = b := by rw [hs2_nr]; simp [hs1_b]
  have hs3_nr : s3.natReg =
      Function.update (Function.update (Function.update (Function.update (Function.update s2.natReg
        N_ADDR1 (n + 64 + (startOut isTour + pLen)))
        (n + 64 + (startOut isTour + pLen)) anext)
        N_OUT_IDX (startOut isTour + pLen + 1))
        N_ADDR1 (n + 64 + (startOut isTour + pLen + 1)))
        (n + 64 + (startOut isTour + pLen + 1)) b := by
    simp [s3, part3, execStraight, advance, hs2_ob, hs2_oi, hs2_one, hs2_an, hs2_b,
      hne_out1 N_OUT_IDX (by decide), hne_out1 N_ONE (by decide), hne_out1 N_OUT_BASE (by decide),
      hne_out1 N_B (by decide)]
  have hs3_rr : s3.realReg = s.realReg := hs2_rr
  -- Combinatorial equality: q₀.vertices = [anext, b] and output = P ++ [anext, b]!
  have hA_nodup : A.Nodup := (List.nodup_append.mp (hPA.nodup_iff.mpr (uVerts_nodup isTour n))).2.1
  have hq0_eq : q₀.vertices = [anext, b] := by
    have h := route_of_len_two hA_nodup (readSlice_length _ _ _) hbA q₀ hq₀_perm hq₀_fin
    have hA0 : A.getD 0 0 = u := readSlice_getD s.natReg (2 * n + 64) 2 0 (by omega)
    have hA1 : A.getD 1 0 = v := readSlice_getD s.natReg (2 * n + 64) 2 1 (by omega)
    dsimp only at h
    rw [hA0, hA1] at h
    exact h
  have hout_eq : readSlice s3.natReg (n + 64 + startOut isTour) Ulen = P ++ [anext, b] := by
    have hlen : Ulen = (pLen + 1) + 1 := by omega
    rw [hlen, readSlice_append_one, readSlice_append_one, List.append_assoc]
    congr 1
    · apply readSlice_eq_of_eq
      intro i hi
      rw [hs3_nr, Function.update_of_ne (by omega), Function.update_of_ne (by dsimp [N_ADDR1]; omega),
          Function.update_of_ne (by dsimp [N_OUT_IDX]; omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by dsimp [N_ADDR1]; omega),
          hs2_nr, Function.update_of_ne (by dsimp [N_ANEXT]; omega),
          hs1_nr, Function.update_of_ne (by dsimp [N_V]; omega),
          Function.update_of_ne (by dsimp [N_ADDR1]; omega),
          Function.update_of_ne (by dsimp [N_U]; omega)]
    · have ha1 : n + 64 + startOut isTour + pLen = n + 64 + (startOut isTour + pLen) := by omega
      have ha2 : n + 64 + startOut isTour + (pLen + 1) = n + 64 + (startOut isTour + pLen + 1) := by omega
      have hv1 : s3.natReg (n + 64 + startOut isTour + pLen) = anext := by
        rw [hs3_nr, Function.update_of_ne (by omega), Function.update_of_ne (by dsimp [N_ADDR1]; omega),
            Function.update_of_ne (by dsimp [N_OUT_IDX]; omega), ha1, Function.update_self]
      have hv2 : s3.natReg (n + 64 + startOut isTour + (pLen + 1)) = b := by
        rw [hs3_nr, ha2, Function.update_self]
      rw [hv1, hv2]; rfl
  have hpres : ∀ r < 64, r ≠ N_ADDR1 → r ≠ N_OUT_IDX → r ≠ N_ANEXT → r ≠ N_V → r ≠ N_U →
      s3.natReg r = s.natReg r := by
    intro r hr h1 h2 h3 h4 h5
    rw [hs3_nr, Function.update_of_ne (hne_out2 r hr), Function.update_of_ne h1,
        Function.update_of_ne h2, Function.update_of_ne (hne_out1 r hr), Function.update_of_ne h1,
        hs2_nr, Function.update_of_ne h3, hs1_nr, Function.update_of_ne h4,
        Function.update_of_ne h1, Function.update_of_ne h5]
  refine ⟨s3, ((hr1.trans hr2).trans hr3).mono (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [execStraight_pc part3 hst3, hs2pc]
    simp [finishTwoProg, ifProg, part3, Nat.add_assoc]
  · constructor
    · rw [hpres N_N (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe.hN
    · rw [hpres N_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe.hOne
    · rw [hpres N_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe.hZero
    · rw [hpres N_TWO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe.hTwo
    · rw [hpres N_THREE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe.hThree
    · rw [hpres N_OUT_BASE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe.hOutBase
    · rw [hpres N_ACT_BASE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbe.hActBase
    · rw [hs3_rr]; exact hbe.hROne
    · rw [hs3_rr]; exact hbe.hRSix
    · rw [hs3_rr]; exact hbe.hRThree
  · intro ht
    have hne1 : n + 64 ≠ n + 64 + (startOut isTour + pLen) := by simp [startOut, ht]
    have hne2 : n + 64 ≠ n + 64 + (startOut isTour + pLen + 1) := by simp [startOut, ht]
    rw [hs3_nr, Function.update_of_ne hne2, Function.update_of_ne (by dsimp [N_ADDR1]; omega),
        Function.update_of_ne (by dsimp [N_OUT_IDX]; omega), Function.update_of_ne hne1,
        Function.update_of_ne (by dsimp [N_ADDR1]; omega),
        hs2_nr, Function.update_of_ne (by dsimp [N_ANEXT]; omega),
        hs1_nr, Function.update_of_ne (by dsimp [N_V]; omega),
        Function.update_of_ne (by dsimp [N_ADDR1]; omega),
        Function.update_of_ne (by dsimp [N_U]; omega)]
    exact h0 ht
  · rw [hout_eq, ← hq0_eq]
    exact (List.Perm.append_left P hq₀_perm).trans hPA
  · intro t ht
    rw [hout_eq, ← hq0_eq]
    exact hq₀_opt t ht

lemma spec_corePath {prog off isTour n w oracle limit W_eff}
    (hc : Contains prog off (corePathProg isTour))
    (hstep : endpointStep) (horacle : validEndpoints oracle)
    (hU : 3 ≤ uLen isTour n) (hlim : uLen isTour n ≤ limit)
    (hW_nonneg : 0 ≤ W_eff) (hW_bound : ∀ x y, |wEff isTour (undirected w) x y| ≤ W_eff)
    (s : Registers) (hpc : s.pc = off)
    (henv : BaseEnv n s) (hW : s.realReg R_W = W_eff) :
    ∃ s', Reaches prog w oracle limit s (30 * n * n * n + 35 * n * n + 70 * n + 70) s' ∧
      s'.pc = off + (corePathProg isTour).length ∧
      BaseEnv n s' ∧
      (isTour = true → s'.natReg (n + 64) = 0) ∧
      (readSlice s'.natReg (n + 64 + startOut isTour) (uLen isTour n)).Perm (uVerts isTour n) ∧
      (∀ t, t.Perm (uVerts isTour n) →
        pathCost (wEff isTour (undirected w)) (readSlice s'.natReg (n + 64 + startOut isTour) (uLen isTour n)) ≤
          pathCost (wEff isTour (undirected w)) t) := by
  have hn : 3 ≤ n := by cases isTour <;> dsimp [uLen] at hU <;> omega
  obtain ⟨s1, hr1, hs1pc, hbe1, hW1, h01, hM1, hMR1, hOI1, hA1⟩ :=
    spec_initA hc.seq_left hU s hpc henv hW
  obtain ⟨s2, hr2, hs2pc, hinv2⟩ :=
    spec_initQuery hc.seq_right.seq_left horacle hU hlim s1 hs1pc hbe1 hW1 h01 hM1 hMR1 hOI1 hA1
  obtain ⟨s3, hr3, hs3pc, hinv3⟩ :=
    spec_mainLoop (by simpa [Nat.add_assoc] using hc.seq_right.seq_right.seq_left)
      hstep horacle hU hlim hW_nonneg hW_bound (uLen isTour n - 3) s2
      (by simpa [Nat.add_assoc] using hs2pc) hinv2
  obtain ⟨s4, hr4, hs4pc, hbe4, h04, hperm4, hopt4⟩ :=
    spec_finishTwo (by simpa [Nat.add_assoc] using hc.seq_right.seq_right.seq_right)
      hU s3 (by simpa [Nat.add_assoc] using hs3pc) hinv3
  refine ⟨s4, (((hr1.trans hr2).trans hr3).trans hr4).mono ?_, ?_, hbe4, h04, hperm4, hopt4⟩
  · nlinarith only [hn]
  · rw [hs4pc]; simp [corePathProg, Nat.add_assoc]

lemma spec_tourThree {prog off n w oracle limit}
    (hc : Contains prog off tourThreeProg) (hn : n = 3)
    (s : Registers) (hpc : s.pc = off) (henv : BaseEnv n s) :
    ∃ s', Reaches prog w oracle limit s 5 s' ∧
      s'.pc = off + tourThreeProg.length ∧
      BaseEnv n s' ∧
      readSlice s'.natReg (n + 64) n = [0, 1, 2] := by
  have hst : ∀ c ∈ tourThreeProg, isStraightInstr c = true := by
    intro c h; simp [tourThreeProg] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit tourThreeProg s
  have hr1 : Reaches prog w oracle limit s 5 s1 :=
    reaches_straight tourThreeProg s hc hst hpc
  have hs1pc : s1.pc = off + tourThreeProg.length := by rw [execStraight_pc tourThreeProg hst, hpc]
  have hs1_nr : s1.natReg =
      Function.update (Function.update (Function.update (Function.update (Function.update s.natReg
        (n + 64) 0) N_ADDR1 (n + 64 + 1)) (n + 64 + 1) 1) N_ADDR1 (n + 64 + 2)) (n + 64 + 2) 2 := by
    subst hn
    simp [s1, tourThreeProg, execStraight, advance, henv.hOutBase, henv.hZero, henv.hOne, henv.hTwo]
  have hpres : ∀ r < 64, r ≠ N_ADDR1 → s1.natReg r = s.natReg r := by
    intro r hr hne
    rw [hs1_nr, Function.update_of_ne (by omega), Function.update_of_ne hne,
        Function.update_of_ne (by omega), Function.update_of_ne hne, Function.update_of_ne (by omega)]
  refine ⟨s1, hr1, hs1pc, ?_, ?_⟩
  · constructor
    · rw [hpres N_N (by decide) (by decide)]; exact henv.hN
    · rw [hpres N_ONE (by decide) (by decide)]; exact henv.hOne
    · rw [hpres N_ZERO (by decide) (by decide)]; exact henv.hZero
    · rw [hpres N_TWO (by decide) (by decide)]; exact henv.hTwo
    · rw [hpres N_THREE (by decide) (by decide)]; exact henv.hThree
    · rw [hpres N_OUT_BASE (by decide) (by decide)]; exact henv.hOutBase
    · rw [hpres N_ACT_BASE (by decide) (by decide)]; exact henv.hActBase
    · exact henv.hROne
    · exact henv.hRSix
    · exact henv.hRThree
  · subst hn
    simp only [readSlice, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append]
    rw [hs1_nr]
    simp [Function.update_of_ne, N_ADDR1]

lemma walkCost_eq_of_mem {n : ℕ} {w₁ w₂ : ℕ → ℕ → ℝ}
    (heq : ∀ i < n, ∀ j < n, w₁ i j = w₂ i j) :
    ∀ (u : ℕ) (ms : List ℕ) (v : ℕ), u < n → (∀ x ∈ ms, x < n) → v < n →
      walkCost w₁ u ms v = walkCost w₂ u ms v
  | u, [], v, hu, _, hv => by simp [walkCost, heq u hu v hv]
  | u, x :: xs, v, hu, hms, hv => by
    have hx : x < n := hms x (by simp)
    have hxs : ∀ y ∈ xs, y < n := fun y hy => hms y (by simp [hy])
    simp only [walkCost, heq u hu x hx, walkCost_eq_of_mem heq x xs v hx hxs hv]

lemma pathCost_eq_of_perm {n : ℕ} {w₁ w₂ : ℕ → ℕ → ℝ}
    (heq : ∀ i < n, ∀ j < n, w₁ i j = w₂ i j) {t : List ℕ} (ht : t.Perm (List.range n)) :
    pathCost w₁ t = pathCost w₂ t := by
  cases t with
  | nil => rfl
  | cons a rest =>
    cases hrev : rest.reverse with
    | nil =>
      have : rest = [] := List.reverse_eq_nil_iff.mp hrev
      subst this; rfl
    | cons b midRev =>
      have hrest : rest = midRev.reverse ++ [b] := by
        have := congrArg List.reverse hrev
        simpa using this
      rw [hrest]
      have hmem : ∀ x ∈ a :: (midRev.reverse ++ [b]), x < n := by
        intro x hx
        exact List.mem_range.mp (ht.subset (by simpa [hrest] using hx))
      have ha : a < n := hmem a (by simp)
      have hb : b < n := hmem b (by simp)
      have hmid : ∀ x ∈ midRev.reverse, x < n := fun x hx => hmem x (by simp [hx])
      have hp1 : pathCost w₁ (a :: (midRev.reverse ++ [b])) = walkCost w₁ a midRev.reverse b := by
        simpa [Route.vertices, Route.cost] using (route_cost_eq_pathCost w₁ ⟨a, midRev.reverse, b⟩).symm
      have hp2 : pathCost w₂ (a :: (midRev.reverse ++ [b])) = walkCost w₂ a midRev.reverse b := by
        simpa [Route.vertices, Route.cost] using (route_cost_eq_pathCost w₂ ⟨a, midRev.reverse, b⟩).symm
      rw [hp1, hp2, walkCost_eq_of_mem heq a midRev.reverse b ha hmid hb]

lemma tourCost_eq_of_perm {n : ℕ} {w₁ w₂ : ℕ → ℕ → ℝ}
    (heq : ∀ i < n, ∀ j < n, w₁ i j = w₂ i j) {t : List ℕ} (ht : t.Perm (List.range n)) :
    tourCost w₁ t = tourCost w₂ t := by
  cases t with
  | nil => rfl
  | cons a rest =>
    have hmem : ∀ x ∈ a :: rest, x < n := fun x hx => List.mem_range.mp (ht.subset hx)
    exact walkCost_eq_of_mem heq a rest a (hmem a (by simp)) (fun x hx => hmem x (by simp [hx])) (hmem a (by simp))

lemma spec_recoverProg_path (hstep : endpointStep) :
    recovery validEndpoints admissiblePath := by
  refine ⟨recoverProg false, 8, ?_⟩
  intro oracle horacle n hn w cap input init
  have hcap_ge_n : n ≤ cap := by
    have h1 : n + 1 ≤ (n + 1) ^ 8 := Nat.le_self_pow (by omega) (n + 1)
    omega
  have hc0 : Contains (recoverProg false) 0 (recoverProg false) := Contains.self _
  -- Step 1: initConstProg
  obtain ⟨s1, hr1, hs1pc, hbe1, hW1⟩ :=
    spec_initConst (n := n) (w := input) (oracle := oracle) (limit := cap)
      hc0.seq_left init rfl (by simp [init, N_N])
  -- Step 2: computeWProg
  obtain ⟨s2, hr2, hs2pc, hbe2, hW2_nn, hW2_bd, _⟩ :=
    spec_computeW (w := input) (oracle := oracle) (limit := cap)
      hc0.seq_right.seq_left hn s1 hs1pc hbe1 hW1
  have hW2_global : ∀ x y, |wEff false (undirected input) x y| ≤ s2.realReg R_W := by
    intro x y
    simp only [wEff, Bool.false_eq_true, ite_false]
    by_cases hxy : x < n ∧ y < n
    · exact hW2_bd x hxy.1 y hxy.2
    · have hzero : undirected input x y = 0 := by
        simp only [undirected, input]
        rw [if_neg (by omega)]
      rw [hzero, abs_zero]
      exact hW2_nn
  -- Step 3: corePathProg false
  have hc_core : Contains (recoverProg false) (0 + initConstProg.length + computeWProg.length) (corePathProg false) := by
    simpa [recoverProg, Nat.add_assoc] using hc0.seq_right.seq_right.seq_left
  obtain ⟨s3, hr3, hs3pc, hbe3, _, hperm3, hopt3⟩ :=
    spec_corePath hc_core hstep horacle (by simpa [uLen] using hn) (by simpa [uLen] using hcap_ge_n)
      hW2_nn hW2_global s2 (by simpa [Nat.add_assoc] using hs2pc) hbe2 rfl
  -- Step 4: finalCopyProg
  have hc_copy : Contains (recoverProg false)
      (0 + initConstProg.length + computeWProg.length + (corePathProg false).length) finalCopyProg := by
    simpa [recoverProg, Nat.add_assoc] using hc0.seq_right.seq_right.seq_right
  obtain ⟨s4, hr4, hs4pc, hcopy4⟩ :=
    spec_finalCopy (w := input) (oracle := oracle) (limit := cap)
      hc_copy hn s3 (by simpa [Nat.add_assoc] using hs3pc) hbe3
  have hs4_end : s4.pc = (recoverProg false).length := by
    rw [hs4pc]; simp [recoverProg, Nat.add_assoc]
  have hhalt : (recoverProg false)[s4.pc]? = none := List.getElem?_eq_none (by omega)
  have hbound : initConstProg.length + (8 * n * n + 8 * n + 8) +
      (30 * n * n * n + 35 * n * n + 70 * n + 70) + (7 * n + 25) ≤ cap := by
    have h4 : (n + 1) ^ 8 = (n + 1) ^ 5 * (n + 1) ^ 3 := by ring
    have h5 : 1024 ≤ (n + 1) ^ 5 := by
      have : 4 ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have h6 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h7 : 1024 * n ^ 3 ≤ (n + 1) ^ 8 := by
      rw [h4]; exact Nat.mul_le_mul h5 h6
    have hlen : initConstProg.length = 11 := rfl
    have hcube : n * n * n = n ^ 3 := by ring
    have hsq : n * n ≤ n ^ 3 := by nlinarith only [hn, hcube]
    dsimp [cap]
    nlinarith only [hn, h7, hlen, hcube, hsq]
  have hdone : run (recoverProg false) input oracle cap cap init = s4 :=
    ((((hr1.trans hr2).trans hr3).trans hr4).to_cap hbound hhalt)
  rw [hdone]
  refine ⟨hhalt, ?_⟩
  have hmap : (List.range n).map s4.natReg = readSlice s3.natReg (n + 64) n := by
    simp only [readSlice, List.map_eq_map_iff]
    intro i hi
    exact hcopy4 i (List.mem_range.mp hi)
  rw [hmap]
  simp only [startOut, uLen, uVerts, Bool.false_eq_true, ite_false, Nat.add_zero] at hperm3 hopt3
  have hwEff_f : wEff false (undirected input) = undirected input := by funext x y; simp [wEff]
  rw [hwEff_f] at hopt3
  have heq_in : ∀ i < n, ∀ j < n, undirected input i j = undirected w i j :=
    fun _ hi _ hj => undirected_input_eq n w hi hj
  refine ⟨hperm3, fun t ht => ?_⟩
  rw [← pathCost_eq_of_perm heq_in hperm3, ← pathCost_eq_of_perm heq_in ht]
  exact hopt3 t ht

lemma spec_recoverProg_tour (hstep : endpointStep) (hCFP : cycleFromPath) :
    recovery validEndpoints admissibleTour := by
  refine ⟨recoverProg true, 8, ?_⟩
  intro oracle horacle n hn w cap input init
  have hcap_ge_n : n ≤ cap := by
    have h1 : n + 1 ≤ (n + 1) ^ 8 := Nat.le_self_pow (by omega) (n + 1)
    omega
  have hc0 : Contains (recoverProg true) 0 (recoverProg true) := Contains.self _
  -- Step 1: initConstProg
  obtain ⟨s1, hr1, hs1pc, hbe1, hW1⟩ :=
    spec_initConst (n := n) (w := input) (oracle := oracle) (limit := cap)
      hc0.seq_left init rfl (by simp [init, N_N])
  -- Step 2: computeWProg
  obtain ⟨s2, hr2, hs2pc, hbe2, hW2_nn, hW2_bd, _⟩ :=
    spec_computeW (w := input) (oracle := oracle) (limit := cap)
      hc0.seq_right.seq_left hn s1 hs1pc hbe1 hW1
  -- Step 3: ifLeN N_N N_THREE tourThreeProg (seq [.rtimes R_W R_W R_THREE] (corePathProg true))
  let branchProg := ifLeN N_N N_THREE tourThreeProg (seq [.rtimes R_W R_W R_THREE] (corePathProg true))
  let offB := 0 + initConstProg.length + computeWProg.length
  have hc_branch : Contains (recoverProg true) offB branchProg := by
    simpa [recoverProg, branchProg, offB, Nat.add_assoc] using hc0.seq_right.seq_right.seq_left
  have hs2pc' : s2.pc = offB := by simpa [offB, Nat.add_assoc] using hs2pc
  have hbranch : ∃ s3, Reaches (recoverProg true) input oracle cap s2
      (30 * n * n * n + 35 * n * n + 70 * n + 80) s3 ∧
      s3.pc = offB + branchProg.length ∧
      BaseEnv n s3 ∧
      admissibleTour n (undirected input) (readSlice s3.natReg (n + 64) n) := by
    by_cases hn3 : n ≤ 3
    · have hneq3 : n = 3 := by omega
      have hle : s2.natReg N_N ≤ s2.natReg N_THREE := by rw [hbe2.hN, hbe2.hThree]; exact hn3
      let baseT := {s2 with pc := offB + 1}
      have hbeT : BaseEnv n baseT :=
        ⟨hbe2.hN, hbe2.hOne, hbe2.hZero, hbe2.hTwo, hbe2.hThree, hbe2.hOutBase, hbe2.hActBase,
         hbe2.hROne, hbe2.hRSix, hbe2.hRThree⟩
      obtain ⟨s3a, hr3a, hs3apc, hbe3a, hout3a⟩ :=
        spec_tourThree hc_branch.ifLeN_then hneq3 baseT rfl hbeT
      have hr3 := reaches_ifLeN_true hc_branch (s := s2) hs2pc' hle hr3a hs3apc
      have hbe3_out : BaseEnv n {s3a with pc := offB + branchProg.length} :=
        ⟨hbe3a.hN, hbe3a.hOne, hbe3a.hZero, hbe3a.hTwo, hbe3a.hThree, hbe3a.hOutBase, hbe3a.hActBase,
         hbe3a.hROne, hbe3a.hRSix, hbe3a.hRThree⟩
      refine ⟨{s3a with pc := offB + branchProg.length}, hr3.mono (by omega), rfl, hbe3_out, ?_⟩
      change admissibleTour n (undirected input) (readSlice s3a.natReg (n + 64) n)
      rw [hout3a]
      have hrange3 : List.range n = [0, 1, 2] := by rw [hneq3]; rfl
      refine ⟨by rw [hrange3], fun s hs => ?_⟩
      rw [hrange3] at hs
      rw [tourCost_three (undirected input) (undirected_symm input) [0, 1, 2] (List.Perm.refl _),
          tourCost_three (undirected input) (undirected_symm input) s hs]
    · have hn4 : 4 ≤ n := by omega
      have hgt : ¬ s2.natReg N_N ≤ s2.natReg N_THREE := by rw [hbe2.hN, hbe2.hThree]; omega
      let offE := offB + (tourThreeProg.length + 2)
      let baseE := {s2 with pc := offE}
      have hc_else : Contains (recoverProg true) offE (seq [.rtimes R_W R_W R_THREE] (corePathProg true)) :=
        hc_branch.ifLeN_else
      -- First instruction of else branch: .rtimes R_W R_W R_THREE
      let s2b := execStraight input oracle cap [.rtimes R_W R_W R_THREE] baseE
      have hr2b : Reaches (recoverProg true) input oracle cap baseE 1 s2b :=
        reaches_straight [.rtimes R_W R_W R_THREE] baseE hc_else.seq_left
          (by intro c h; simp at h; subst h; rfl) rfl
      have hs2bpc : s2b.pc = offE + 1 :=
        execStraight_pc [.rtimes R_W R_W R_THREE] (by intro c h; simp at h; subst h; rfl) baseE
      have hbe2b : BaseEnv n s2b := by
        constructor <;> simp [s2b, baseE, execStraight, advance, Function.update,
          hbe2.hN, hbe2.hOne, hbe2.hZero, hbe2.hTwo, hbe2.hThree,
          hbe2.hOutBase, hbe2.hActBase, hbe2.hROne, hbe2.hRSix, hbe2.hRThree]
      have hW2b : s2b.realReg R_W = 3 * s2.realReg R_W := by
        simp [s2b, baseE, execStraight, advance, hbe2.hRThree]; ring
      have hW2_glob_base : ∀ x y, |undirected input x y| ≤ s2.realReg R_W := by
        intro x y
        by_cases hxy : x < n ∧ y < n
        · exact hW2_bd x hxy.1 y hxy.2
        · have hzero : undirected input x y = 0 := by
            simp only [undirected, input]
            rw [if_neg (by omega)]
          rw [hzero, abs_zero]
          exact hW2_nn
      have hW2b_bound : ∀ x y, |wEff true (undirected input) x y| ≤ 3 * s2.realReg R_W := by
        intro x y
        simp only [wEff, ite_true, shifted]
        have h1 := hW2_glob_base x y
        have h2 := hW2_glob_base 0 x
        have h3 := hW2_glob_base 0 y
        calc |undirected input x y + -undirected input 0 x + -undirected input 0 y|
            ≤ |undirected input x y + -undirected input 0 x| + |-undirected input 0 y| := abs_add_le _ _
          _ ≤ |undirected input x y| + |-undirected input 0 x| + |-undirected input 0 y| := by
              linarith [abs_add_le (undirected input x y) (-undirected input 0 x)]
          _ = |undirected input x y| + |undirected input 0 x| + |undirected input 0 y| := by
              rw [abs_neg, abs_neg]
          _ ≤ 3 * s2.realReg R_W := by linarith
      obtain ⟨s3a, hr3a, hs3apc, hbe3a, h03a, hperm3a, hopt3a⟩ :=
        spec_corePath (w := input) (oracle := oracle) (limit := cap)
          hc_else.seq_right hstep horacle (by dsimp [uLen]; omega) (by dsimp [uLen]; omega)
          (by linarith) hW2b_bound s2b hs2bpc hbe2b hW2b
      have hr_else : Reaches (recoverProg true) input oracle cap baseE
          (1 + (30 * n * n * n + 35 * n * n + 70 * n + 70)) s3a :=
        hr2b.trans hr3a
      have hs3apc' : s3a.pc = offB + branchProg.length := by
        rw [hs3apc]
        simp only [offE, branchProg, ifLeN, seq, List.length_append, List.length_cons,
          List.length_nil, shiftProg, List.length_map]
        omega
      have hr3 := reaches_ifLeN_false hc_branch (s := s2) hs2pc' hgt hr_else
      refine ⟨s3a, hr3.mono (by omega), hs3apc', hbe3a, ?_⟩
      have hcons : readSlice s3a.natReg (n + 64) n =
          0 :: readSlice s3a.natReg (n + 64 + 1) (n - 1) := by
        cases hnm : n with
        | zero => omega
        | succ m =>
          have h0 : s3a.natReg (m + 1 + 64) = 0 := by simpa [hnm] using h03a rfl
          simp only [readSlice, List.range_succ_eq_map, List.map_cons, List.map_map,
            Nat.add_zero, Nat.add_sub_cancel, Function.comp_def, h0]
          congr 1
          apply List.map_congr_left
          intro i _; congr 1; omega
      rw [hcons]
      exact admissibleTour_of_cycleFromPath hCFP n hn4 (undirected input) (undirected_symm input)
        (readSlice s3a.natReg (n + 64 + 1) (n - 1)) hperm3a hopt3a
  obtain ⟨s3, hr3, hs3pc, hbe3, htour3⟩ := hbranch
  -- Step 4: finalCopyProg
  have hc_copy : Contains (recoverProg true) (offB + branchProg.length) finalCopyProg := by
    simpa [recoverProg, branchProg, offB, Nat.add_assoc] using hc0.seq_right.seq_right.seq_right
  obtain ⟨s4, hr4, hs4pc, hcopy4⟩ :=
    spec_finalCopy (w := input) (oracle := oracle) (limit := cap) hc_copy hn s3 hs3pc hbe3
  have hs4_end : s4.pc = (recoverProg true).length := by
    rw [hs4pc]; simp [recoverProg, branchProg, offB, Nat.add_assoc]
  have hhalt : (recoverProg true)[s4.pc]? = none := List.getElem?_eq_none (by omega)
  have hbound : initConstProg.length + (8 * n * n + 8 * n + 8) +
      (30 * n * n * n + 35 * n * n + 70 * n + 80) + (7 * n + 25) ≤ cap := by
    have h4 : (n + 1) ^ 8 = (n + 1) ^ 5 * (n + 1) ^ 3 := by ring
    have h5 : 1024 ≤ (n + 1) ^ 5 := by
      have : 4 ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have h6 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h7 : 1024 * n ^ 3 ≤ (n + 1) ^ 8 := by
      rw [h4]; exact Nat.mul_le_mul h5 h6
    have hlen : initConstProg.length = 11 := rfl
    have hcube : n * n * n = n ^ 3 := by ring
    have hsq : n * n ≤ n ^ 3 := by nlinarith only [hn, hcube]
    dsimp [cap]
    nlinarith only [hn, h7, hlen, hcube, hsq]
  have hdone : run (recoverProg true) input oracle cap cap init = s4 :=
    ((((hr1.trans hr2).trans hr3).trans hr4).to_cap hbound hhalt)
  rw [hdone]
  refine ⟨hhalt, ?_⟩
  have hmap : (List.range n).map s4.natReg = readSlice s3.natReg (n + 64) n := by
    simp only [readSlice, List.map_eq_map_iff]
    intro i hi
    exact hcopy4 i (List.mem_range.mp hi)
  rw [hmap]
  have heq_in : ∀ i < n, ∀ j < n, undirected input i j = undirected w i j :=
    fun _ hi _ hj => undirected_input_eq n w hi hj
  refine ⟨htour3.1, fun t ht => ?_⟩
  rw [← tourCost_eq_of_perm heq_in htour3.1, ← tourCost_eq_of_perm heq_in ht]
  exact htour3.2 t ht

end OMA.P_mo_515627_R1_H3

theorem OMA.solution : OMA.R_mo_515627_R1.H3 := fun hstep =>
  ⟨OMA.P_mo_515627_R1_H3.spec_recoverProg_path hstep,
   fun hCFP => OMA.P_mo_515627_R1_H3.spec_recoverProg_tour hstep hCFP⟩

