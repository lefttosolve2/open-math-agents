import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of the amplification step: Dinur-Steurer repetition + constructive amplification

`H1` is the Dinur-Steurer alphabet-free parallel repetition bound for projection
games, stated over raw finite data (a normalized weight function and an
acceptance predicate with the projection property); the rate is
`(1 - 1/10240000)^t` from a base value at most `1 - 1/800`.

`H2` is the constructive amplification: for every error pair there are `d`, `t`
and a polynomial-time transformation of translation multigraphs into simple
unique-games instances whose completeness and soundness clauses hold, the
soundness clause consuming the raw repetition bound (as in `H1`) for the
subdivided edge list of the input.

`main` derives that raw repetition bound from `H1` applied to the subdivided
game (base value at most `399/400` by the four-edge subdivision counting bound)
and passes it to `H2`.
-/

namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_wp_unique_games_conjecture

namespace Helpers

theorem countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.countP_append, ih, List.map_cons, List.sum_cons]

/-- `find?` returns the element when it is the only one satisfying the test. -/
theorem find?_some_of_unique {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), p x = true → x ∈ l → (∀ y ∈ l, p y = true → y = x) →
      l.find? p = some x
  | [], x, _, hmem, _ => by cases hmem
  | a :: l, x, hx, hmem, huniq => by
      cases hp : p a with
      | true =>
          have hax : a = x := huniq a (List.Mem.head _) hp
          subst hax
          rw [List.find?_cons, hp]
      | false =>
          rw [List.find?_cons, hp]
          have hxl : x ∈ l := by
            rcases List.mem_cons.mp hmem with h | h
            · rw [h] at hx; rw [hx] at hp; exact absurd hp (by simp)
            · exact h
          exact find?_some_of_unique p l x hx hxl
            (fun y hy hy' => huniq y (List.Mem.tail _ hy) hy')

/-- A `Nodup` mapped list means the map is injective on members. -/
theorem eq_of_nodup_map {α β : Type} (g : α → β) :
    ∀ (l : List α) (a b : α), (l.map g).Nodup → a ∈ l → b ∈ l → g a = g b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, a, b, hnodup, ha, hb, hg => by
      have hd := List.nodup_cons.mp hnodup
      have hnotin : g x ∉ List.map g l := hd.1
      have key : ∀ u ∈ x :: l, ∀ v ∈ x :: l, g u = g v → u = v := by
        intro u hu v hv huv
        rcases List.mem_cons.mp hu with hu | hu
        · rcases List.mem_cons.mp hv with hv | hv
          · rw [hu, hv]
          · have hgx : g x = g v := by rw [← hu]; exact huv
            exact absurd (show g x ∈ List.map g l by rw [hgx]; exact List.mem_map_of_mem hv)
              hnotin
        · rcases List.mem_cons.mp hv with hv | hv
          · have hgx : g x = g u := by rw [← hv]; exact huv.symm
            exact absurd (show g x ∈ List.map g l by rw [hgx]; exact List.mem_map_of_mem hu)
              hnotin
          · exact eq_of_nodup_map g l u v hd.2 hu hv huv
      exact key a ha b hb hg


theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem vec_add_self {s : ℕ} (v : Fin s → ZMod 2) : v + v = 0 :=
  funext fun j => zmod2_add_self (v j)


/-! ## The char-2 flip for translation constraints -/

/-- For a translation constraint over `Fin s → ZMod 2`, the two orientations of
the satisfaction test coincide (char 2). -/
theorem char2_flip {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) {π : Equiv.Perm (Fin q)}
    {u : Fin s → ZMod 2} (hu : ∀ i, c (π i) = c i + u) (x y : Fin q) :
    decide (y = π x) = decide (x = π y) := by
  have h1 : ∀ x y : Fin q, y = π x → x = π y := by
    intro x y h
    have hcy : c y = c x + u := by rw [← hu x]; rw [h]
    have hcpx : c (π y) = c y + u := hu y
    have hz : c x + u + u = c x := by rw [add_assoc, vec_add_self, add_zero]
    have : c (π y) = c x := by rw [hcpx, hcy]; omega
    exact (c.injective this).symm
  by_cases hh : y = π x
  · rw [decide_eq_true hh, decide_eq_true (h1 x y hh)]
  · have hny : ¬ (x = π y) := fun hc => hh (h1 y x hc)
    rw [decide_eq_false hh, decide_eq_false hny]


/-- The four gadget edges for one occurrence, with the auxiliary vertices taken
as parameters: `u - p`, `m - p`, `m - r`, `v - r` (the last carries `π`). -/
def subQuad' {n q Q : ℕ} (hQ : n ≤ n + Q) (e : Fin n × Fin n × Equiv.Perm (Fin q))
    (m : Fin (n + Q)) (p r : Fin (Q + Q)) :
    List (Fin (n + Q) × Fin (Q + Q) × Equiv.Perm (Fin q)) :=
  [(e.1.castLE hQ, p, 1), (m, p, 1), (m, r, 1), (e.2.1.castLE hQ, r, e.2.2)]

/-- The subdivision of the whole occurrence list, by position. -/
def subEdgesGo {n q : ℕ} (Q : ℕ) (hQ : n ≤ n + Q) :
    ∀ (i : ℕ) (l : List (Fin n × Fin n × Equiv.Perm (Fin q))),
      i + l.length = Q → List (Fin (n + Q) × Fin (Q + Q) × Equiv.Perm (Fin q))
  | i, [], _ => []
  | i, e :: rest, h =>
      have h' : i + (rest.length + 1) = Q := by simpa using h
      subQuad' hQ e ⟨n + i, by omega⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩ ++
        subEdgesGo Q hQ (i + 1) rest (by omega)

/-- Subdivided edge list of an occurrence list. -/
def subEdges {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q))) :
    List (Fin (n + es.length) × Fin (es.length + es.length) × Equiv.Perm (Fin q)) :=
  subEdgesGo es.length (by omega) 0 es (Nat.zero_add es.length)

/-- Per-occurrence soundness: the four gadget edges cannot all be satisfied
unless the original edge is (in the flipped, char-2 sense). -/
theorem subQuad'_count_le {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    {Q : ℕ} (hQ : n ≤ n + Q) (e : Fin n × Fin n × Equiv.Perm (Fin q))
    {u : Fin s → ZMod 2} (hu : ∀ j, c (e.2.2 j) = c j + u)
    (m : Fin (n + Q)) (p r : Fin (Q + Q))
    (F : Fin (n + Q) → Fin q) (G' : Fin (Q + Q) → Fin q)
    (b : Fin n → Fin q) (hb : ∀ x : Fin n, F (x.castLE hQ) = b x) :
    (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤
      3 + (if decide (b e.2.1 = e.2.2 (b e.1)) then 1 else 0) := by
  classical
  by_cases hbv : b e.2.1 = e.2.2 (b e.1)
  · have hlen : (subQuad' hQ e m p r).length = 4 := by simp [subQuad']
    have hle : (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤ (subQuad' hQ e m p r).length :=
      List.countP_le_length
    rw [hlen] at hle
    rw [if_pos (by simp [hbv])]
    omega
  · rw [if_neg (by simp [hbv])]
    by_contra hgt
    push_neg at hgt
    have hlen : (subQuad' hQ e m p r).length = 4 := by simp [subQuad']
    have hcount : (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) = 4 := by
      have hle := List.countP_le_length
        (p := fun E => decide (G' E.2.1 = E.2.2 (F E.1))) (l := subQuad' hQ e m p r)
      rw [hlen] at hle
      omega
    have hall := (List.countP_eq_length.mp hcount)
    have hC1 : G' r = e.2.2 (F (e.2.1.castLE hQ)) := by
      have h := hall (e.2.1.castLE hQ, r, e.2.2) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hC2 : G' r = F m := by
      have h := hall (m, r, (1 : Equiv.Perm (Fin q))) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hC3 : G' p = F m := by
      have h := hall (m, p, (1 : Equiv.Perm (Fin q))) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hC4 : G' p = F (e.1.castLE hQ) := by
      have h := hall (e.1.castLE hQ, p, (1 : Equiv.Perm (Fin q))) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hchain : b e.1 = e.2.2 (b e.2.1) := by
      rw [← hb e.2.1, ← hb e.1]
      rw [← hC4, hC3, ← hC2, hC1]
    have hflip : decide (b e.1 = e.2.2 (b e.2.1)) = decide (b e.2.1 = e.2.2 (b e.1)) :=
      char2_flip c hu (b e.2.1) (b e.1)
    rw [decide_eq_true hchain] at hflip
    exact hbv (by simpa using hflip.symm)

/-- Soundness transfer for the whole subdivision: every coloring of the
subdivided edges satisfies at most `3Q` plus the original count. -/
theorem subEdgesGo_count_le {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    {Q : ℕ} (hQ : n ≤ n + Q)
    (F : Fin (n + Q) → Fin q) (G' : Fin (Q + Q) → Fin q)
    (b : Fin n → Fin q) (hb : ∀ x : Fin n, F (x.castLE hQ) = b x)
    (i : ℕ) (subList : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (htrans : ∀ e ∈ subList, ∃ u, ∀ j, c (e.2.2 j) = c j + u)
    (hsub : i + subList.length = Q) :
    (subEdgesGo Q hQ i subList hsub).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤
      3 * subList.length + subList.countP
        (fun e => decide (b e.2.1 = e.2.2 (b e.1))) := by
  induction subList generalizing i with
  | nil =>
      have hnil : subEdgesGo Q hQ i [] hsub = [] := rfl
      rw [hnil, List.countP_nil, List.countP_nil, List.length_nil]
  | cons e rest ih =>
      have hsub' : i + (rest.length + 1) = Q := by simpa using hsub
      have hrw : subEdgesGo Q hQ i (e :: rest) hsub =
          subQuad' hQ e ⟨n + i, by omega⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩ ++
            subEdgesGo Q hQ (i + 1) rest (by omega) := rfl
      rw [hrw, List.countP_append]
      obtain ⟨u, hu⟩ := htrans e (List.Mem.head _)
      have hquad := subQuad'_count_le c hQ e hu
        ⟨n + i, by omega⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩ F G' b hb
      have hrest := ih (i + 1) (fun e' he' => htrans e' (List.Mem.tail _ he'))
        (by omega)
      have hcount : (e :: rest).countP (fun e' => decide (b e'.2.1 = e'.2.2 (b e'.1))) =
          rest.countP (fun e' => decide (b e'.2.1 = e'.2.2 (b e'.1))) +
            (if decide (b e.2.1 = e.2.2 (b e.1)) then 1 else 0) := by
        rw [List.countP_cons]
      rw [hcount]
      omega

/-- Extension of an original coloring to the subdivided left vertices:
originals keep their value, middles take the source's value. -/
def extF {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q))) (b : Fin n → Fin q)
    (x : Fin (n + es.length)) : Fin q :=
  Fin.addCases b (fun i => b es[i].1) x

/-- Extension of an original coloring to the subdivided right vertices:
`p`-auxiliaries take the source's value, `r`-auxiliaries the pushed target value. -/
def extG {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q))) (b : Fin n → Fin q)
    (y : Fin (es.length + es.length)) : Fin q :=
  Fin.addCases (fun i => b es[i].1) (fun i => es[i].2.2 (b es[i].2.1)) y

theorem extF_orig {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (x : Fin n) :
    extF es b (x.castLE (by omega : n ≤ n + es.length)) = b x := by
  simp [extF, Fin.addCases, Fin.castLE, Fin.castLT]

theorem extF_mid {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (i : Fin es.length) :
    extF es b (Fin.natAdd n i) = b es[i].1 := by
  simp [extF, Fin.addCases, Fin.natAdd]

theorem extG_left {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (i : Fin es.length) :
    extG es b (Fin.castAdd es.length i) = b es[i].1 := by
  simp [extG, Fin.addCases, Fin.castAdd, Fin.castLE, Fin.castLT]

theorem extG_right {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (i : Fin es.length) :
    extG es b (Fin.natAdd es.length i) = es[i].2.2 (b es[i].2.1) := by
  simp [extG, Fin.addCases, Fin.natAdd]

/-- Per-occurrence exact count for the extension coloring. -/
theorem subQuad'_count_eq {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    {Q : ℕ} (hQ : n ≤ n + Q) (e : Fin n × Fin n × Equiv.Perm (Fin q))
    {u : Fin s → ZMod 2} (hu : ∀ j, c (e.2.2 j) = c j + u)
    (m : Fin (n + Q)) (p r : Fin (Q + Q))
    (b : Fin n → Fin q) (F : Fin (n + Q) → Fin q) (G' : Fin (Q + Q) → Fin q)
    (hF : F (e.1.castLE hQ) = b e.1 ∧ F m = b e.1 ∧ F (e.2.1.castLE hQ) = b e.2.1)
    (hG : G' p = b e.1 ∧ G' r = e.2.2 (b e.2.1)) :
    (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) =
      3 + (if decide (b e.2.1 = e.2.2 (b e.1)) then 1 else 0) := by
  classical
  have hpf : e.2.2 (b e.2.1) = b e.1 → b e.2.1 = e.2.2 (b e.1) := by
    intro h
    have h1 : c (b e.1) = c (b e.2.1) + u := by rw [← hu (b e.2.1), h]
    have h2 : c (e.2.2 (b e.1)) = c (b e.2.1) := by
      rw [hu (b e.1), h1, add_assoc, vec_add_self, add_zero]
    exact (c.injective h2).symm
  have hpr : b e.2.1 = e.2.2 (b e.1) → e.2.2 (b e.2.1) = b e.1 := by
    intro h
    have h1 : c (b e.2.1) = c (b e.1) + u := by rw [← hu (b e.1), h]
    have h2 : c (e.2.2 (b e.2.1)) = c (b e.1) := by
      rw [hu (b e.2.1), h1, add_assoc, vec_add_self, add_zero]
    exact c.injective h2
  simp only [subQuad', List.countP_cons, List.countP_nil, Equiv.Perm.coe_one, id_eq,
    hG.1, hG.2, hF.1, hF.2.1, hF.2.2]
  by_cases hI3 : e.2.2 (b e.2.1) = b e.1
  · by_cases hS : b e.2.1 = e.2.2 (b e.1)
    · simp_all
    · exact absurd (hpf hI3) hS
  · by_cases hS : b e.2.1 = e.2.2 (b e.1)
    · exact absurd (hpr hS) hI3
    · simp_all


/-! ## The flatMap form of the subdivision (inline-able, no recursion) -/

/-- The subdivision in flatMap form over `Fin`-typed positions. -/
noncomputable def subEdgesF {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (hQ : n ≤ n + es.length) :
    List (Fin (n + es.length) × Fin (es.length + es.length) × Equiv.Perm (Fin q)) :=
  (Finset.univ.toList (α := Fin es.length)).flatMap fun i =>
    subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
      ⟨es.length + i.val, by omega⟩

/-- Summing a per-position indicator over `Fin es.length` is `countP`. -/
theorem sum_fin_indicator_eq_countP_get {NL NR q : ℕ}
    (es : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (p : Fin NL × Fin NR × Equiv.Perm (Fin q) → Bool) :
    ∑ i : Fin es.length, (if p es[i] then (1 : ℕ) else 0) = es.countP p := by
  induction es with
  | nil => simp
  | cons e rest ih =>
      show ∑ i : Fin (rest.length + 1), (if p (e :: rest)[i] then (1 : ℕ) else 0) = _
      rw [Fin.sum_univ_succ (f := fun i : Fin (rest.length + 1) =>
        if p (e :: rest)[i] then (1 : ℕ) else 0)]
      have h0 : (e :: rest)[(0 : Fin (rest.length + 1))] = e := rfl
      have hidx : ∀ i : Fin rest.length, (e :: rest)[i.succ] = rest[i] := by
        intro i; simp [Fin.val_succ]
      rw [h0, Finset.sum_congr rfl (fun i _ => by rw [hidx i]), ih, List.countP_cons]
      by_cases hp : p e = true
      · simp only [hp, if_true]
        omega
      · simp only [hp, Bool.not_eq_true] at *
        omega

/-- Soundness transfer, flatMap form. -/
theorem subEdgesF_count_le {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (htrans : ∀ e ∈ es, ∃ u, ∀ j, c (e.2.2 j) = c j + u)
    (F : Fin (n + es.length) → Fin q) (G' : Fin (es.length + es.length) → Fin q)
    (b : Fin n → Fin q) (hb : ∀ x : Fin n, F (x.castLE (by omega)) = b x) :
    (subEdgesF es (by omega)).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤
      3 * es.length + es.countP
        (fun e => decide (b e.2.1 = e.2.2 (b e.1))) := by
  classical
  rw [subEdgesF, countP_flatMap]
  have hper : ∀ i : Fin es.length,
      ((subQuad' (by omega : n ≤ n + es.length) (es[i])
          ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1)))) ≤
      3 + (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0) := by
    intro i
    obtain ⟨u, hu⟩ := htrans es[i] (List.getElem_mem i.isLt)
    exact subQuad'_count_le c (by omega : n ≤ n + es.length) (es[i]) hu
      ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩ F G' b
      (fun x => hb x)
  -- convert the list sum to a Finset sum
  have hsum : ((Finset.univ.toList (α := Fin es.length)).map
      (fun i => (subQuad' (by omega : n ≤ n + es.length) (es[i])
        ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))))).sum =
      ∑ i : Fin es.length, (subQuad' (by omega : n ≤ n + es.length) (es[i])
        ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) := by
    simp [Finset.toList, List.sum_ofFn]
  rw [hsum]
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin es.length)))
    (fun i _ => hper i)
  have hsplit : ∑ i : Fin es.length,
      (3 + (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0)) =
      3 * es.length + ∑ i : Fin es.length,
        (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ac_rfl
  rw [hsplit] at hle
  have hsum2 : ∑ i : Fin es.length,
      (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0) =
      es.countP (fun e => decide (b e.2.1 = e.2.2 (b e.1))) :=
    sum_fin_indicator_eq_countP_get es
      (fun e => decide (b e.2.1 = e.2.2 (b e.1)))
  rw [hsum2] at hle
  exact hle

theorem sum_countP_at_eq_length {NL NR q : ℕ}
    (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q))) :
    ∑ p : Fin NL × Fin NR,
        E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) = E.length := by
  induction E with
  | nil => simp
  | cons e E' ih =>
      have hsingle : ∑ p : Fin NL × Fin NR,
          (if decide (e.1 = p.1 ∧ e.2.1 = p.2) = true then (1 : ℕ) else 0) = 1 := by
        refine (Finset.sum_eq_single (e.1, e.2.1) (fun b _ hb => ?_)
          (fun hcon => absurd (Finset.mem_univ _) hcon)).trans ?_
        · rw [if_neg]
          by_contra hcon
          have hp := of_decide_eq_true hcon
          exact hb (by rw [hp.1, hp.2])
        · simp
      simp only [List.countP_cons]
      rw [Finset.sum_add_distrib, ih, hsingle, List.length_cons]

theorem raw_grouping {NL NR q : ℕ} (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (hnodup : (E.map fun e => (e.1, e.2.1)).Nodup)
    (f : Fin NL → Fin q) (g : Fin NR → Fin q) :
    ∑ p : Fin NL × Fin NR,
        (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) *
          (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
            then 1 else 0) : ℕ) =
      E.countP (fun e => decide (g e.2.1 = e.2.2 (f e.1))) := by
  classical
  have hwit : ∀ i : Fin E.length,
      (if decide (∃ e ∈ E, e.1 = E[i].1 ∧ e.2.1 = E[i].2.1 ∧
          g E[i].2.1 = e.2.2 (f E[i].1)) then 1 else 0) =
      (if decide (g E[i].2.1 = E[i].2.2 (f E[i].1)) then 1 else 0) := by
    intro i
    by_cases hsat : g E[i].2.1 = E[i].2.2 (f E[i].1)
    · rw [if_pos (decide_eq_true hsat), if_pos (decide_eq_true
        ⟨E[i], List.getElem_mem i.isLt, rfl, rfl, hsat⟩)]
    · have hnsat : ¬(decide (g E[i].2.1 = E[i].2.2 (f E[i].1)) = true) := by
        simp only [decide_eq_true_eq]
        exact hsat
      rw [if_neg hnsat]
      by_cases hex : ∃ e ∈ E, e.1 = E[i].1 ∧ e.2.1 = E[i].2.1 ∧
          g E[i].2.1 = e.2.2 (f E[i].1)
      · obtain ⟨e, he, h1, h2, h3⟩ := hex
        have hep : e = E[i] :=
          eq_of_nodup_map (fun e => (e.1, e.2.1)) E e E[i] hnodup he
            (List.getElem_mem i.isLt) (by rw [h1, h2])
        exact False.elim (absurd (hep ▸ h3) hsat)
      · rw [if_neg (by
          simp only [decide_eq_true_eq]
          exact hex)]
  have hpair : ∀ p : Fin NL × Fin NR,
      E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) =
      ∑ i : Fin E.length,
        (if decide (E[i].1 = p.1 ∧ E[i].2.1 = p.2) then 1 else 0) :=
    fun p => (sum_fin_indicator_eq_countP_get E
      (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2))).symm
  rw [Finset.sum_congr rfl (fun p _ => by rw [hpair p, Finset.sum_mul]),
    Finset.sum_comm,
    (sum_fin_indicator_eq_countP_get E
      (fun e => decide (g e.2.1 = e.2.2 (f e.1)))).symm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine (Finset.sum_eq_single (E[i].1, E[i].2.1)
    (fun b _ hb => ?_) (fun hcon => absurd (Finset.mem_univ _) hcon)).trans ?_
  · have hnb : ¬(decide (E[i].1 = b.1 ∧ E[i].2.1 = b.2) = true) := by
      intro hcon
      have hp := of_decide_eq_true hcon
      exact hb (by rw [hp.1, hp.2])
    rw [if_neg hnb]
    simp
  · rw [if_pos (decide_eq_true (⟨rfl, rfl⟩ : E[i].1 = E[i].1 ∧ E[i].2.1 = E[i].2.1)),
      one_mul, hwit i]

theorem countP_point_le_one {α β : Type} [DecidableEq β] (l : List α) (f : α → β)
    (hnd : (l.map f).Nodup) (x : β) :
    l.countP (fun a => decide (f a = x)) ≤ 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [List.countP_cons]
      by_cases h : f a = x
      · have h0 : rest.countP (fun b => decide (f b = x)) = 0 := by
          rcases Nat.eq_zero_or_pos (rest.countP (fun b => decide (f b = x))) with h1 | h1
          · exact h1
          · obtain ⟨b, hb, hb'⟩ := List.countP_pos_iff.mp h1
            have hbf : f b = f a := (of_decide_eq_true hb').trans h.symm
            have hfa : f a ∈ rest.map f := by rw [← hbf]; exact List.mem_map_of_mem hb
            exact False.elim ((List.nodup_cons.mp hnd).1 hfa)
        rw [if_pos (by simp [h])]
        omega
      · rw [if_neg (by simp [h])]
        exact le_trans (ih (List.nodup_cons.mp hnd).2) le_rfl

theorem subQuad'_pair_nodup {n q Q : ℕ} (hQ : n ≤ n + Q)
    (e : Fin n × Fin n × Equiv.Perm (Fin q)) (i : ℕ) (hi : i < Q)
    (hm : (n + i : ℕ) < n + Q) :
    ((subQuad' hQ e ⟨n + i, hm⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩).map
      fun E => (E.1, E.2.1)).Nodup := by
  have hu : (e.1.castLE hQ : Fin (n + Q)) ≠ ⟨n + i, hm⟩ := by
    intro hcon
    have hval : (e.1.castLE hQ : Fin (n + Q)).val = (⟨n + i, hm⟩ : Fin (n + Q)).val :=
      congrArg Fin.val hcon
    simp only [Fin.val_mk, Fin.castLE] at hval
    omega
  have hv : (e.2.1.castLE hQ : Fin (n + Q)) ≠ ⟨n + i, hm⟩ := by
    intro hcon
    have hval : (e.2.1.castLE hQ : Fin (n + Q)).val = (⟨n + i, hm⟩ : Fin (n + Q)).val :=
      congrArg Fin.val hcon
    simp only [Fin.val_mk, Fin.castLE] at hval
    omega
  have hpr : (⟨i, by omega⟩ : Fin (Q + Q)) ≠ ⟨Q + i, by omega⟩ := by
    intro hcon
    have hval : (⟨i, by omega⟩ : Fin (Q + Q)).val = (⟨Q + i, by omega⟩ : Fin (Q + Q)).val :=
      congrArg Fin.val hcon
    simp only [Fin.val_mk] at hval
    omega
  simp only [subQuad', List.map_cons, List.nodup_cons]
  simp_all
  exact fun h => hv h.symm

theorem subEdgesF_countP_at_le_one {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (hne : es ≠ []) (hQ : n ≤ n + es.length)
    (x : Fin (n + es.length)) (y : Fin (es.length + es.length)) :
    (subEdgesF es hQ).countP (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≤ 1 := by
  classical
  have hQ1 : 1 ≤ es.length := List.length_pos_of_ne_nil hne
  have hle : ∀ i : Fin es.length,
      (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≤ 1 := by
    intro i
    have hpred : (fun e : Fin (n + es.length) × Fin (es.length + es.length) ×
          Equiv.Perm (Fin q) => decide (e.1 = x ∧ e.2.1 = y)) =
        (fun e : Fin (n + es.length) × Fin (es.length + es.length) ×
          Equiv.Perm (Fin q) => decide ((e.1, e.2.1) = (x, y))) := by
      funext e
      by_cases h1 : e.1 = x ∧ e.2.1 = y
      · simp [h1, Prod.ext_iff]
      · simp [h1, Prod.ext_iff]
    rw [hpred]
    exact countP_point_le_one (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩) (fun e => (e.1, e.2.1))
      (subQuad'_pair_nodup hQ (es[i]) i.val i.isLt (by omega)) (x, y)
  have hdet : ∀ i : Fin es.length,
      (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≠ 0 →
      i.val = y.val ∨ es.length + i.val = y.val := by
    intro i hpos
    obtain ⟨a, ha, ha'⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    simp only [subQuad', List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | (rfl | hnil)
    · exact Or.inl (congrArg Fin.val (of_decide_eq_true ha').2)
    · exact Or.inl (congrArg Fin.val (of_decide_eq_true ha').2)
    · exact Or.inr (congrArg Fin.val (of_decide_eq_true ha').2)
    · exact Or.inr (congrArg Fin.val (of_decide_eq_true ha').2)
    · simp at hnil
  rw [subEdgesF, countP_flatMap]
  have hsum : ((Finset.univ.toList (α := Fin es.length)).map
      (fun i => (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)))).sum =
      ∑ i : Fin es.length, (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)) := by
    simp [Finset.toList, List.sum_ofFn]
  rw [hsum]
  by_cases hy : y.val < es.length
  · let iy : Fin es.length := ⟨y.val, hy⟩
    have hzero : ∀ b : Fin es.length, b ≠ iy →
        (subQuad' hQ (es[b]) ⟨n + b.val, by omega⟩ ⟨b.val, by omega⟩
          ⟨es.length + b.val, by omega⟩).countP
          (fun e => decide (e.1 = x ∧ e.2.1 = y)) = 0 := by
      intro b hb
      by_contra hpos
      rcases hdet b hpos with h | h
      · have hiy : iy.val = y.val := rfl
        exact hb (Fin.ext (h.trans hiy.symm))
      · omega
    rw [Finset.sum_eq_single iy (fun b _ hb => hzero b hb)
      (fun hcon => absurd (Finset.mem_univ _) hcon)]
    exact hle iy
  · have hyQ : es.length ≤ y.val := by omega
    let iy : Fin es.length := ⟨y.val - es.length, by omega⟩
    have hzero : ∀ b : Fin es.length, b ≠ iy →
        (subQuad' hQ (es[b]) ⟨n + b.val, by omega⟩ ⟨b.val, by omega⟩
          ⟨es.length + b.val, by omega⟩).countP
          (fun e => decide (e.1 = x ∧ e.2.1 = y)) = 0 := by
      intro b hb
      by_contra hpos
      rcases hdet b hpos with h | h
      · omega
      · have hiy : iy.val = y.val - es.length := rfl
        have hbeq : b.val = iy.val := by omega
        exact hb (Fin.ext hbeq)
    rw [Finset.sum_eq_single iy (fun b _ hb => hzero b hb)
      (fun hcon => absurd (Finset.mem_univ _) hcon)]
    exact hle iy

/-- Bridge between `count` on a mapped list and `countP` on the source. -/
theorem count_map_bridge {α β : Type} [DecidableEq β] (l : List α) (f : α → β) (a : β) :
    List.count a (l.map f) = l.countP (fun x => decide (f x = a)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, List.count_cons, List.countP_cons, ih]
      by_cases h : f x = a
      · simp [h]
      · have hne : (f x == a) = false := by
          simp [Bool.eq_false_iff, h]
        rw [if_neg (by simp [hne]), if_neg (by simp [h])]

/-- Length of a filtered list is the count. -/
theorem length_filter_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases h : p x = true
      · rw [List.filter_cons, if_pos h, List.countP_cons, if_pos h]
        simp
        omega
      · rw [List.filter_cons, if_neg h, List.countP_cons, if_neg (by simp [h])]
        omega

/-- All members of a list of length at most one are equal. -/
theorem eq_of_mem_length_le_one {α : Type} (l : List α) (h : l.length ≤ 1)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  match l with
  | [] => cases hx
  | [z] =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · cases hy'
      · cases hx'
  | z :: w :: rest =>
      exfalso
      have h2 : 2 ≤ (z :: w :: rest).length := by simp
      omega

/-- The pair map of a list with at most one edge per ordered pair is Nodup. -/
theorem nodup_map_pair_of_countP {NL NR q : ℕ}
    (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (hle : ∀ (x : Fin NL) (y : Fin NR),
      E.countP (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≤ 1) :
    (E.map fun e => (e.1, e.2.1)).Nodup := by
  induction E with
  | nil => simp
  | cons e rest ih =>
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨e', hr, hp⟩ := List.mem_map.mp hmem
        have hpred_e : decide (e.1 = e.1 ∧ e.2.1 = e.2.1) = true := by
          simp
        have hpred_e' : decide (e'.1 = e.1 ∧ e'.2.1 = e.2.1) = true := by
          simp only [decide_eq_true_eq]
          exact Prod.ext_iff.mp hp
        have h1 : 1 ≤ rest.countP (fun e'' => decide (e''.1 = e.1 ∧ e''.2.1 = e.2.1)) := by
          have hpos : 0 < rest.countP (fun e'' => decide (e''.1 = e.1 ∧ e''.2.1 = e.2.1)) :=
            List.countP_pos_iff.mpr ⟨e', hr, hpred_e'⟩
          omega
        have hcount := hle e.1 e.2.1
        rw [List.countP_cons, if_pos hpred_e] at hcount
        omega
      · exact ih (fun x y => by
          have := hle x y
          rw [List.countP_cons] at this
          omega)

/-- Real version of the grouping: the weighted pair sum equals the fraction. -/
theorem raw_grouping_real {NL NR q : ℕ} (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (hnodup : (E.map fun e => (e.1, e.2.1)).Nodup)
    (f : Fin NL → Fin q) (g : Fin NR → Fin q) (c : ℝ) :
    ∑ p : Fin NL × Fin NR,
        ((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) / c) *
        (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
          then (1 : ℝ) else 0)
    = (E.countP (fun e => decide (g e.2.1 = e.2.2 (f e.1))) : ℝ) / c := by
    have hterm : ∀ p : Fin NL × Fin NR,
        ((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) / c) *
        (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
          then (1 : ℝ) else 0)
        = (((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) *
            (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
              then 1 else 0) : ℕ)) : ℝ) / c := by
      intro p
      by_cases hp : decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧
          g p.2 = e.2.2 (f p.1)) = true
      · rw [if_pos (by simpa using hp), if_pos (by simpa using hp)]
        push_cast
        ring
      · rw [if_neg (by simpa using hp), if_neg (by simpa using hp)]
        push_cast
        ring
    rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.sum_div, ← Nat.cast_sum]
    congr 1
    exact Nat.cast_inj.mpr (raw_grouping E hnodup f g)

end Helpers

open Helpers

/-- Dinur-Steurer parallel repetition for projection games, raw form. -/
def H1 : Prop :=
  ∀ (Q₁ Q₂ A₁ A₂ : Type) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    [Nonempty A₁] [Nonempty A₂] (w : Q₁ × Q₂ → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) (acc : Q₁ → Q₂ → A₁ → A₂ → Bool)
    (hproj : ∀ x y a b b', acc x y a b = true → acc x y a b' = true → b = b')
    (t : ℕ),
    (∀ (f : Q₁ → A₁) (g : Q₂ → A₂),
      ∑ p, w p * (if acc p.1 p.2 (f p.1) (g p.2) then (1 : ℝ) else 0) ≤ 1 - 1 / 800) →
    ∀ (fs : (Fin t → Q₁) → (Fin t → A₁)) (gs : (Fin t → Q₂) → (Fin t → A₂)),
      ∑ X, ∑ Y, (∏ i, w (X i, Y i)) *
        (if ∀ i, acc (X i) (Y i) (fs X i) (gs Y i) then (1 : ℝ) else 0) ≤
        (1 - 1 / 10240000) ^ t

/-- The constructive amplification, consuming the raw repetition bound. -/
def H2 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
  ∃ (d : ℚ) (t : ℕ), 0 < d ∧ 0 < t ∧ (1 - 1 / 10240000 : ℝ) ^ t ≤ ε ∧
  ∀ (q s : ℕ), 2 ≤ q → 1 ≤ s → ∀ c : Fin q ≃ (Fin s → ZMod 2),
  ∃ (k : ℕ) (g : {G : (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []} //
      ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v} →
      OMA.S_wp_unique_games_conjecture.Instance k),
    OMA.S_wp_unique_games_conjecture.PolyTime
      (fun z => ([z.val.1, q, z.val.2.val.length] ++ z.val.2.val.flatMap fun e =>
        [e.1.val, e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap
        OMA.S_wp_unique_games_conjecture.unary)
      OMA.S_wp_unique_games_conjecture.Instance.bits g ∧
    (∀ z, (∃ a : Fin z.val.1 → Fin q, 1 - (d : ℝ) ≤ (z.val.2.val.countP
          (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / z.val.2.val.length) →
      ∃ a, 1 - δ ≤ (g z).fraction a) ∧
    (∀ z, ∀ (E : List (Fin (z.val.1 + z.val.2.val.length) ×
        Fin (z.val.2.val.length + z.val.2.val.length) × Equiv.Perm (Fin q)))
        (hE : E = (Finset.univ.toList (α := Fin z.val.2.val.length)).flatMap
          fun (i : Fin z.val.2.val.length) =>
            [(z.val.2.val[i].1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.castAdd z.val.2.val.length i, 1),
             (Fin.natAdd z.val.1 i, Fin.castAdd z.val.2.val.length i, 1),
             (Fin.natAdd z.val.1 i, Fin.natAdd z.val.2.val.length i, 1),
             (z.val.2.val[i].2.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.natAdd z.val.2.val.length i, z.val.2.val[i].2.2)]),
      (∀ (fs : (Fin t → Fin (z.val.1 + z.val.2.val.length)) → (Fin t → Fin q))
           (gs : (Fin t → Fin (z.val.2.val.length + z.val.2.val.length)) →
             (Fin t → Fin q)),
        ∑ X, ∑ Y, (∏ i, (E.countP
              (fun e => decide (e.1 = X i ∧ e.2.1 = Y i)) : ℝ) /
            (4 * z.val.2.val.length)) *
          (if ∀ i, decide (∃ e ∈ E, e.1 = X i ∧ e.2.1 = Y i ∧
              gs Y i = e.2.2 (fs X i)) then (1 : ℝ) else 0) ≤
            (1 - 1 / 10240000) ^ t) →
      ∀ a, (g z).fraction a ≤ ε)



set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 →
    let Mat := fun q : ℕ => (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}
      let mb := fun {q} (G : Mat q) => ([G.1,q,G.2.val.length] ++ G.2.val.flatMap fun e =>
        [e.1.val,e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary
      let frac := fun {q} (G : Mat q) (a : Fin G.1 → Fin q) =>
        (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length
      let trans := fun {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) =>
        ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v
      ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ d : ℚ, 0 < d ∧
        ∀ (q s : ℕ), 2 ≤ q → 1 ≤ s → ∀ c : Fin q ≃ (Fin s → ZMod 2),
        ∃ (k : ℕ) (g : {G : Mat q // trans c G} → Instance k), PolyTime (fun z => mb z.val) Instance.bits g ∧
        ∀ z, ((∃ a, 1-(d:ℝ) ≤ frac z.val a) → ∃ a, 1-δ ≤ (g z).fraction a) ∧
          ((∀ a, frac z.val a ≤ 99/100) → ∀ a, (g z).fraction a ≤ ε) := by
  intro h1 h2 Mat mb frac trans eps del heps heps' hdel hdel'
  obtain ⟨d, t, hd, ht, hrate, hcon⟩ := h2 eps del heps heps' hdel hdel'
  refine ⟨d, hd, fun q s hq hs c => ?_⟩
  obtain ⟨k, g, hpoly, hcomp, hsound⟩ := hcon q s hq hs c
  refine ⟨k, g, hpoly, fun z => ⟨fun hc => hcomp z hc, fun hsnd => ?_⟩⟩
  classical
  have hQ1 : 1 ≤ z.val.2.val.length := List.length_pos_of_ne_nil z.val.2.property
  set E : List (Fin (z.val.1 + z.val.2.val.length) ×
      Fin (z.val.2.val.length + z.val.2.val.length) × Equiv.Perm (Fin q)) :=
    (Finset.univ.toList (α := Fin z.val.2.val.length)).flatMap
      fun (i : Fin z.val.2.val.length) =>
        [(z.val.2.val[i].1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
          Fin.castAdd z.val.2.val.length i, 1),
         (Fin.natAdd z.val.1 i, Fin.castAdd z.val.2.val.length i, 1),
         (Fin.natAdd z.val.1 i, Fin.natAdd z.val.2.val.length i, 1),
         (z.val.2.val[i].2.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
          Fin.natAdd z.val.2.val.length i, z.val.2.val[i].2.2)] with hE
  have hw0 : ∀ p : Fin (z.val.1 + z.val.2.val.length) ×
      Fin (z.val.2.val.length + z.val.2.val.length),
      0 ≤ (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
        (4 * z.val.2.val.length) := by
    intro p
    positivity
  have hw1 : ∑ p : Fin (z.val.1 + z.val.2.val.length) ×
      Fin (z.val.2.val.length + z.val.2.val.length),
      (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
        (4 * z.val.2.val.length) = 1 := by
    have hlen : E.length = 4 * z.val.2.val.length := by
      rw [hE]
      simp only [List.length_flatMap]
      rw [show (Finset.univ.toList (α := Fin z.val.2.val.length)).map
          (fun a => ((fun (a : Fin z.val.2.val.length) =>
            [(z.val.2.val[a].1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.castAdd z.val.2.val.length a, 1),
             (Fin.natAdd z.val.1 a, Fin.castAdd z.val.2.val.length a, 1),
             (Fin.natAdd z.val.1 a, Fin.natAdd z.val.2.val.length a, 1),
             (z.val.2.val[a].2.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.natAdd z.val.2.val.length a, z.val.2.val[a].2.2)]) a).length) =
          (Finset.univ.toList (α := Fin z.val.2.val.length)).map (fun _ => 4) from
        List.map_congr_left fun a _ => rfl]
      simp [Finset.toList, List.sum_ofFn]
      omega
    rw [← Finset.sum_div]
    have hsum : ∑ i : Fin (z.val.1 + z.val.2.val.length) ×
        Fin (z.val.2.val.length + z.val.2.val.length),
        (E.countP (fun e => decide (e.1 = i.1 ∧ e.2.1 = i.2)) : ℝ) = (E.length : ℝ) := by
      rw [← Nat.cast_sum]
      exact congrArg _ (sum_countP_at_eq_length E)
    rw [hsum, hlen, Nat.cast_mul, Nat.cast_ofNat]
    refine div_self ?_
    exact_mod_cast (Nat.mul_ne_zero four_ne_zero (Nat.ne_of_gt hQ1))
  have hproj : ∀ (x : Fin (z.val.1 + z.val.2.val.length))
      (y : Fin (z.val.2.val.length + z.val.2.val.length)) (a b b' : Fin q),
      decide (∃ e ∈ E, e.1 = x ∧ e.2.1 = y ∧ b = e.2.2 a) = true →
      decide (∃ e ∈ E, e.1 = x ∧ e.2.1 = y ∧ b' = e.2.2 a) = true → b = b' := by
    have hEconv : E = subEdgesF z.val.2.val
        (Nat.le_add_right z.val.1 z.val.2.val.length) := rfl
    intro x y a b b' hb hb'
    have hle : E.countP (fun e'' => decide (e''.1 = x ∧ e''.2.1 = y)) ≤ 1 := by
      rw [hEconv]
      exact subEdgesF_countP_at_le_one z.val.2.val z.val.2.property
        (Nat.le_add_right z.val.1 z.val.2.val.length) x y
    obtain ⟨e, he, h1, h2, h3⟩ := of_decide_eq_true hb
    obtain ⟨e', he', h1', h2', h3'⟩ := of_decide_eq_true hb'
    have hep : e = e' := by
      refine eq_of_mem_length_le_one (E.filter fun e'' => decide (e''.1 = x ∧ e''.2.1 = y)) ?_
        (List.mem_filter.mpr ⟨he, by simp [h1, h2]⟩) (List.mem_filter.mpr ⟨he', by simp [h1', h2']⟩)
      rw [length_filter_eq_countP]
      exact hle
    rw [← hep] at h3'
    exact h3.trans h3'.symm
  have hbase : ∀ (f : Fin (z.val.1 + z.val.2.val.length) → Fin q)
      (g : Fin (z.val.2.val.length + z.val.2.val.length) → Fin q),
      ∑ p : Fin (z.val.1 + z.val.2.val.length) ×
        Fin (z.val.2.val.length + z.val.2.val.length),
        ((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
          (4 * z.val.2.val.length)) *
        (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
          then (1 : ℝ) else 0) ≤ 1 - 1 / 800 := by
    intro f g
    -- Nodup of the pair map
    have hEnodup : (E.map fun e => (e.1, e.2.1)).Nodup :=
      nodup_map_pair_of_countP E (fun x y => by
        rw [hE]
        exact subEdgesF_countP_at_le_one z.val.2.val z.val.2.property
          (Nat.le_add_right z.val.1 z.val.2.val.length) x y)
    -- apply the real grouping to convert the pair sum into a single countP
    rw [raw_grouping_real E hEnodup f g]
    -- now: countP(E, sat)/(4Q) ≤ 1 - 1/800
    -- equivalently: countP(E, sat) ≤ 4Q * (1 - 1/800)
    have h4Q : (0 : ℝ) < 4 * z.val.2.val.length := by
      have := hQ1
      exact_mod_cast (by omega : (0 : ℕ) < 4 * z.val.2.val.length)
    rw [div_le_iff₀ h4Q, mul_comm]
    -- bound countP(E, sat) ≤ 3Q + orig via the subdivision counting bound
    have hbound : E.countP (fun e => decide (g e.2.1 = e.2.2 (f e.1))) ≤
        3 * z.val.2.val.length + z.val.2.val.countP
          (fun e => decide (f (e.2.1.castLE
            (Nat.le_add_right z.val.1 z.val.2.val.length)) = e.2.2
            (f (e.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length))))) := by
      rw [hE]
      exact subEdgesF_count_le c z.val.2.val z.property f g
        (fun x => f (x.castLE (Nat.le_add_right z.val.1 z.val.2.val.length)))
        (fun x => rfl)
    -- the original countP ≤ 99Q/100 from the 99/100 hypothesis
    have horig : (z.val.2.val.countP
        (fun e => decide ((fun x : Fin z.val.1 => f (x.castLE
          (Nat.le_add_right z.val.1 z.val.2.val.length))) e.2.1 = e.2.2
          ((fun x : Fin z.val.1 => f (x.castLE
            (Nat.le_add_right z.val.1 z.val.2.val.length))) e.1))) : ℝ) /
        z.val.2.val.length ≤ 99 / 100 :=
      hsnd (fun x : Fin z.val.1 => f (x.castLE
        (Nat.le_add_right z.val.1 z.val.2.val.length)))
    have hQpos : (0 : ℝ) < z.val.2.val.length := by
      exact_mod_cast hQ1
    rw [div_le_iff₀ hQpos] at horig
    -- combine: cast(hbound) gives the ℝ bound
    refine le_trans (Nat.cast_le.mpr hbound) ?_
    -- goal: ↑(3Q + orig) ≤ 4*↑Q * (1 - 1/800)
    -- decompose the cast of the sum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    -- goal: (3:ℝ)*↑Q + ↑(orig) ≤ 4*↑Q * (1 - 1/800)
    -- use horig: ↑(orig) ≤ 99/100 * ↑Q  (after the div_le_iff₀ rewrite)
    -- and: 3*↑Q + 99/100*↑Q = 399/100*↑Q ≤ 4*↑Q*(1-1/800) = 799/200*↑Q
    have h399 : ((3:ℝ) + (99:ℝ)/100) * z.val.2.val.length ≤
        4 * z.val.2.val.length * (1 - 1 / 800) := by
      have hQpos : (0 : ℝ) < z.val.2.val.length := by
        exact_mod_cast hQ1
      have hle : ((3:ℝ) + (99:ℝ)/100) ≤ 4 * (1 - 1 / 800) := by norm_num
      calc ((3:ℝ) + (99:ℝ)/100) * z.val.2.val.length ≤
          (4 * (1 - 1/800)) * z.val.2.val.length :=
            mul_le_mul_of_nonneg_right hle hQpos.le
      _ = 4 * z.val.2.val.length * (1 - 1/800) := by ring
    -- combine
    calc (3:ℝ) * z.val.2.val.length + ↑(z.val.2.val.countP
          (fun e => decide (f (e.2.1.castLE
            (Nat.le_add_right z.val.1 z.val.2.val.length)) = e.2.2
            (f (e.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length)))))) ≤
        (3:ℝ) * z.val.2.val.length + (99:ℝ)/100 * z.val.2.val.length := by
          linarith
    _ = ((3:ℝ) + (99:ℝ)/100) * z.val.2.val.length := by ring
    _ ≤ 4 * z.val.2.val.length * (1 - 1 / 800) := h399
  have hrep := @h1 (Fin (z.val.1 + z.val.2.val.length))
    (Fin (z.val.2.val.length + z.val.2.val.length)) (Fin q) (Fin q)
    inferInstance inferInstance inferInstance inferInstance
    (⟨⟨0, by omega⟩⟩ : Nonempty (Fin q)) (⟨⟨0, by omega⟩⟩ : Nonempty (Fin q))
    (fun p => (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
      (4 * z.val.2.val.length))
    hw0 hw1
    (fun x y a b => decide (∃ e ∈ E, e.1 = x ∧ e.2.1 = y ∧ b = e.2.2 a))
    hproj t hbase
  exact hsound z E rfl hrep

end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
