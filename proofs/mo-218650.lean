import OMAStatements.S_mo_218650

/-!
# Proof of MathOverflow 218650

Proves both parts of the explicit relationship between the maximum relator length `m` of a finite
Dehn presentation and the hyperbolicity constant `δ` of the Cayley graph:
1. Every group `(G, gen)` with a finite Dehn presentation of maximum relator length `≤ m` has a
   `15 m²`-hyperbolic Cayley graph. For `m ≤ 1`, free-cancellation edge parity shows `δ = 0`.
   For `m ≥ 2`, a symmetric triangle-cutting construction produces a closed loop `α₀ ++ β₀` of
   length `≤ 28 D` around a maximal-distance vertex `p` on a geodesic side, and a `Bool`-xor
   boundary-crossing parity invariant across disjoint spheres at radii `k (⌊m/2⌋ + 1)` yields
   `(h + 1) K (K + 1) ≤ h |α₀ ++ β₀| ≤ 28 h D`, forcing `D ≤ 15 m²`.
2. The optimistic bound `δ ≤ m / 8` fails on `G = Multiplicative (ZMod 6)` with one generator and
   relators `a⁴ = a⁻²`, `a⁻⁴ = a²` (`m = 6`), where the geodesic triangle `(0, 2, 4)` has vertex `1`
   at distance `1 > 6 / 8` from the other two sides.
-/

namespace Proof218650

open OMA.S_mo_218650
open Classical

noncomputable section

section WordsAndMetric

variable {G S : Type*} [Group G] (gen : S → G)

private def invWord (w : Word S) : Word S :=
  w.reverse.map invLetter

private lemma invLetter_invol (l : Letter S) : invLetter (invLetter l) = l := by
  rcases l with ⟨s, b⟩
  simp [invLetter]

private lemma evalLetter_invLetter (l : Letter S) :
    evalLetter gen (invLetter l) = (evalLetter gen l)⁻¹ := by
  rcases l with ⟨s, b⟩
  cases b <;> simp [invLetter, evalLetter]

private lemma evalWord_nil : evalWord gen ([] : Word S) = 1 := rfl

private lemma evalWord_cons (l : Letter S) (w : Word S) :
    evalWord gen (l :: w) = evalLetter gen l * evalWord gen w := by
  simp [evalWord]

private lemma evalWord_append (w₁ w₂ : Word S) :
    evalWord gen (w₁ ++ w₂) = evalWord gen w₁ * evalWord gen w₂ := by
  simp [evalWord, List.map_append, List.prod_append]

private lemma invWord_length (w : Word S) : (invWord w).length = w.length := by
  simp [invWord]

private lemma invWord_nil : invWord ([] : Word S) = [] := rfl

private lemma invWord_cons (l : Letter S) (w : Word S) :
    invWord (l :: w) = invWord w ++ [invLetter l] := by
  simp [invWord]

private lemma evalWord_invWord (w : Word S) :
    evalWord gen (invWord w) = (evalWord gen w)⁻¹ := by
  induction w with
  | nil => simp [invWord_nil, evalWord_nil]
  | cons l ls ih =>
    rw [invWord_cons, evalWord_append, evalWord_cons, ih, evalWord_cons, evalWord_nil, mul_one,
      evalLetter_invLetter, mul_inv_rev]

private lemma exists_word_of_gen (hgen : Subgroup.closure (Set.range gen) = ⊤) (x y : G) :
    ∃ w : Word S, x * evalWord gen w = y := by
  have hmem : x⁻¹ * y ∈ Subgroup.closure (Set.range gen) := by
    rw [hgen]; trivial
  suffices h : ∃ w : Word S, evalWord gen w = x⁻¹ * y by
    rcases h with ⟨w, hw⟩
    exact ⟨w, by rw [hw, mul_inv_cancel_left]⟩
  refine Subgroup.closure_induction (p := fun g _ => ∃ w : Word S, evalWord gen w = g) ?_ ?_ ?_ ?_
    hmem
  · rintro _ ⟨s, rfl⟩
    exact ⟨[(s, true)], by simp [evalWord, evalLetter]⟩
  · exact ⟨[], rfl⟩
  · rintro g₁ g₂ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    exact ⟨w₁ ++ w₂, by rw [evalWord_append, hw₁, hw₂]⟩
  · rintro g _ ⟨w, hw⟩
    exact ⟨invWord w, by rw [evalWord_invWord, hw]⟩

private lemma wordDist_le_of_eq {x y : G} {w : Word S} (h : x * evalWord gen w = y) :
    wordDist gen x y ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, h⟩

private lemma exists_geodesic (hgen : Subgroup.closure (Set.range gen) = ⊤) (x y : G) :
    ∃ w : Word S, IsGeodesic gen x y w := by
  have hne : { n : ℕ | ∃ w : Word S, w.length = n ∧ x * evalWord gen w = y }.Nonempty := by
    rcases exists_word_of_gen gen hgen x y with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  rcases Nat.sInf_mem hne with ⟨w, hlen, heq⟩
  exact ⟨w, heq, hlen⟩

private lemma wordDist_self (x : G) : wordDist gen x x = 0 :=
  Nat.eq_zero_of_le_zero (wordDist_le_of_eq gen (w := []) (by simp [evalWord_nil]))

private lemma wordDist_eq_zero_iff (hgen : Subgroup.closure (Set.range gen) = ⊤) (x y : G) :
    wordDist gen x y = 0 ↔ x = y := by
  constructor
  · intro h0
    rcases exists_geodesic gen hgen x y with ⟨w, hw, hlen⟩
    rw [h0] at hlen
    have hnil : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simpa [evalWord_nil] using hw
  · rintro rfl
    exact wordDist_self gen x

private lemma wordDist_symm (hgen : Subgroup.closure (Set.range gen) = ⊤) (x y : G) :
    wordDist gen x y = wordDist gen y x := by
  apply le_antisymm
  · rcases exists_geodesic gen hgen y x with ⟨w, hw, hlen⟩
    have h1 : x * evalWord gen (invWord w) = y := by
      rw [evalWord_invWord, ← hw, mul_inv_cancel_right]
    calc wordDist gen x y ≤ (invWord w).length := wordDist_le_of_eq gen h1
      _ = w.length := invWord_length w
      _ = wordDist gen y x := hlen
  · rcases exists_geodesic gen hgen x y with ⟨w, hw, hlen⟩
    have h1 : y * evalWord gen (invWord w) = x := by
      rw [evalWord_invWord, ← hw, mul_inv_cancel_right]
    calc wordDist gen y x ≤ (invWord w).length := wordDist_le_of_eq gen h1
      _ = w.length := invWord_length w
      _ = wordDist gen x y := hlen

private lemma wordDist_triangle (hgen : Subgroup.closure (Set.range gen) = ⊤) (x y z : G) :
    wordDist gen x z ≤ wordDist gen x y + wordDist gen y z := by
  rcases exists_geodesic gen hgen x y with ⟨w₁, hw₁, hl₁⟩
  rcases exists_geodesic gen hgen y z with ⟨w₂, hw₂, hl₂⟩
  have h12 : x * evalWord gen (w₁ ++ w₂) = z := by
    rw [evalWord_append, ← mul_assoc, hw₁, hw₂]
  calc wordDist gen x z ≤ (w₁ ++ w₂).length := wordDist_le_of_eq gen h12
    _ = w₁.length + w₂.length := List.length_append
    _ = wordDist gen x y + wordDist gen y z := by rw [hl₁, hl₂]

private lemma wordDist_step_le_one (x : G) (l : Letter S) :
    wordDist gen x (x * evalLetter gen l) ≤ 1 :=
  wordDist_le_of_eq gen (w := [l]) (by simp [evalWord_cons, evalWord_nil])

private lemma walkVertices_length (x : G) (w : Word S) :
    (walkVertices gen x w).length = w.length + 1 := by
  induction w generalizing x with
  | nil => rfl
  | cons l ls ih => simp [walkVertices, ih]

private lemma walkVertices_getElem (x : G) (w : Word S) (i : ℕ) (hi : i ≤ w.length) :
    (walkVertices gen x w)[i]'(by rw [walkVertices_length]; omega) =
      x * evalWord gen (w.take i) := by
  induction w generalizing x i with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hi
    subst hi
    simp [walkVertices, evalWord_nil]
  | cons l ls ih =>
    cases i with
    | zero => simp [walkVertices, evalWord_nil]
    | succ j =>
      simp only [walkVertices, List.getElem_cons_succ, List.take_succ_cons, evalWord_cons]
      rw [ih (x * evalLetter gen l) j (by simpa using hi), mul_assoc]

private lemma mem_walkVertices_iff (x : G) (w : Word S) (v : G) :
    v ∈ walkVertices gen x w ↔ ∃ i ≤ w.length, v = x * evalWord gen (w.take i) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i ≤ w.length := by rw [walkVertices_length] at hi; omega
    exact ⟨i, hi', walkVertices_getElem gen x w i hi'⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [walkVertices_length]; omega, walkVertices_getElem gen x w i hi⟩

private lemma start_mem_walkVertices (x : G) (w : Word S) : x ∈ walkVertices gen x w := by
  rw [mem_walkVertices_iff]
  exact ⟨0, Nat.zero_le _, by simp [evalWord_nil]⟩

private lemma end_mem_walkVertices (x : G) (w : Word S) :
    x * evalWord gen w ∈ walkVertices gen x w := by
  rw [mem_walkVertices_iff]
  exact ⟨w.length, le_rfl, by simp⟩

private lemma mem_walkVertices_append (x : G) (w₁ w₂ : Word S) (v : G) :
    v ∈ walkVertices gen x (w₁ ++ w₂) ↔
      v ∈ walkVertices gen x w₁ ∨ v ∈ walkVertices gen (x * evalWord gen w₁) w₂ := by
  induction w₁ generalizing x with
  | nil =>
    simp only [List.nil_append, evalWord_nil, mul_one, walkVertices, List.mem_singleton]
    constructor
    · intro hv; exact Or.inr hv
    · rintro (rfl | hv)
      · exact start_mem_walkVertices gen v w₂
      · exact hv
  | cons l ls ih =>
    simp only [List.cons_append, walkVertices, List.mem_cons, evalWord_cons, ← mul_assoc]
    rw [ih (x * evalLetter gen l)]
    tauto

private lemma mem_walkVertices_invWord (x : G) (w : Word S) (v : G) :
    v ∈ walkVertices gen (x * evalWord gen w) (invWord w) ↔ v ∈ walkVertices gen x w := by
  induction w generalizing x with
  | nil => simp [invWord_nil, evalWord_nil, walkVertices]
  | cons l ls ih =>
    rw [invWord_cons, mem_walkVertices_append, evalWord_cons, ← mul_assoc,
      ih (x * evalLetter gen l)]
    have hback : x * evalLetter gen l * evalWord gen ls * evalWord gen (invWord ls) =
        x * evalLetter gen l := by
      rw [evalWord_invWord, mul_inv_cancel_right]
    rw [hback]
    have hs := start_mem_walkVertices gen (x * evalLetter gen l) ls
    simp only [walkVertices, List.mem_cons, List.not_mem_nil, or_false, evalLetter_invLetter,
      mul_inv_cancel_right]
    constructor
    · rintro (h | rfl | rfl)
      · exact Or.inr h
      · exact Or.inr hs
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h

private lemma geodesic_subsegment {x y : G} {w : Word S} (hg : IsGeodesic gen x y w)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    IsGeodesic gen (x * evalWord gen (w.take i)) (x * evalWord gen (w.take j))
      ((w.drop i).take (j - i)) := by
  have hsplit : w.take i ++ (w.drop i).take (j - i) = w.take j := by
    have : w.take j = (w.take j).take i ++ (w.take j).drop i := (List.take_append_drop i _).symm
    rw [this, List.take_take, Nat.min_eq_left hij, List.drop_take]
  have hsplit2 : w.take j ++ w.drop j = w := List.take_append_drop j w
  have heq : x * evalWord gen (w.take i) * evalWord gen ((w.drop i).take (j - i)) =
      x * evalWord gen (w.take j) := by
    rw [mul_assoc, ← evalWord_append, hsplit]
  have hlen : ((w.drop i).take (j - i)).length = j - i := by
    simp [List.length_take, List.length_drop]
    omega
  refine ⟨heq, le_antisymm ?_ (wordDist_le_of_eq gen heq)⟩
  by_contra hlt
  push Not at hlt
  have hne : { n : ℕ | ∃ u : Word S, u.length = n ∧
      x * evalWord gen (w.take i) * evalWord gen u = x * evalWord gen (w.take j) }.Nonempty :=
    ⟨((w.drop i).take (j - i)).length, _, rfl, heq⟩
  rcases Nat.sInf_mem hne with ⟨u, hul, hueq⟩
  set w' := w.take i ++ u ++ w.drop j
  have hw' : x * evalWord gen w' = y := by
    calc x * evalWord gen w'
        = x * evalWord gen (w.take i) * evalWord gen u * evalWord gen (w.drop j) := by
          simp [w', evalWord_append, mul_assoc]
      _ = x * evalWord gen (w.take j) * evalWord gen (w.drop j) := by rw [hueq]
      _ = x * evalWord gen (w.take j ++ w.drop j) := by rw [mul_assoc, ← evalWord_append]
      _ = y := by rw [hsplit2, hg.1]
  have hle := wordDist_le_of_eq gen hw'
  rw [← hg.2] at hle
  have hlen' : w'.length = i + u.length + (w.length - j) := by
    simp [w', List.length_append, List.length_take, List.length_drop]
    omega
  change u.length = wordDist gen _ _ at hul
  omega

private lemma geodesic_dist_take {x y : G} {w : Word S} (hg : IsGeodesic gen x y w)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    wordDist gen (x * evalWord gen (w.take i)) (x * evalWord gen (w.take j)) = j - i := by
  have hsub := geodesic_subsegment gen hg hij hj
  have hlen : ((w.drop i).take (j - i)).length = j - i := by
    simp [List.length_take, List.length_drop]
    omega
  rw [← hsub.2, hlen]

private lemma geodesic_dist_abs (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {x y : G} {w : Word S} (hg : IsGeodesic gen x y w)
    {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    wordDist gen (x * evalWord gen (w.take i)) (x * evalWord gen (w.take j)) =
      if i ≤ j then j - i else i - j := by
  split_ifs with h
  · exact geodesic_dist_take gen hg h hj
  · rw [wordDist_symm gen hgen]
    exact geodesic_dist_take gen hg (by omega) hi

private lemma mem_walkVertices_subword (x : G) (w : Word S) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.length) {v : G}
    (hv : v ∈ walkVertices gen (x * evalWord gen (w.take i)) ((w.drop i).take (j - i))) :
    v ∈ walkVertices gen x w := by
  rw [mem_walkVertices_iff] at hv ⊢
  rcases hv with ⟨k, hk, rfl⟩
  have hlen : ((w.drop i).take (j - i)).length = j - i := by
    simp [List.length_take, List.length_drop]
    omega
  have hk' : k ≤ j - i := by omega
  have htake : w.take i ++ ((w.drop i).take (j - i)).take k = w.take (i + k) := by
    rw [List.take_take, Nat.min_eq_left hk']
    have : w.take (i + k) = (w.take (i + k)).take i ++ (w.take (i + k)).drop i :=
      (List.take_append_drop i _).symm
    rw [this, List.take_take, Nat.min_eq_left (Nat.le_add_right i k), List.drop_take]
    simp
  refine ⟨i + k, by omega, ?_⟩
  rw [mul_assoc, ← evalWord_append, htake]

private lemma geodesic_evalLetter_ne_one {x y : G} {w : Word S} (hg : IsGeodesic gen x y w)
    {l : Letter S} (hl : l ∈ w) : evalLetter gen l ≠ 1 := by
  intro heq
  rcases List.append_of_mem hl with ⟨p, s, rfl⟩
  have hev : x * evalWord gen (p ++ s) = y := by
    have := hg.1
    simp only [evalWord_append, evalWord_cons, heq, one_mul] at this ⊢
    exact this
  have hle := wordDist_le_of_eq gen hev
  rw [← hg.2] at hle
  simp [List.length_append] at hle

end WordsAndMetric

section CaseLeOne

variable {G S : Type*} [Group G] (gen : S → G)

private def edgeParity (p q x : G) : Word S → Bool
  | [] => false
  | l :: ls =>
    let hit := decide ((x = p ∧ x * evalLetter gen l = q) ∨ (x = q ∧ x * evalLetter gen l = p))
    xor hit (edgeParity p q (x * evalLetter gen l) ls)

private lemma edgeParity_append (p q x : G) (w₁ w₂ : Word S) :
    edgeParity gen p q x (w₁ ++ w₂) =
      xor (edgeParity gen p q x w₁) (edgeParity gen p q (x * evalWord gen w₁) w₂) := by
  induction w₁ generalizing x with
  | nil => simp [edgeParity, evalWord_nil]
  | cons l ls ih =>
    simp only [List.cons_append, edgeParity, evalWord_cons, ← mul_assoc]
    rw [ih (x * evalLetter gen l), Bool.xor_assoc]

private lemma edgeParity_freeCancel (p q x : G) (pre suf : Word S) (l : Letter S) :
    edgeParity gen p q x (pre ++ [l, invLetter l] ++ suf) =
      edgeParity gen p q x (pre ++ suf) := by
  rw [List.append_assoc, edgeParity_append, edgeParity_append, edgeParity_append]
  have hmid : evalWord gen [l, invLetter l] = 1 := by
    simp [evalWord_cons, evalWord_nil, evalLetter_invLetter]
  rw [hmid, mul_one]
  set y := x * evalWord gen pre
  have hcancel : edgeParity gen p q y [l, invLetter l] = false := by
    simp only [edgeParity, evalLetter_invLetter, mul_inv_cancel_right, Bool.xor_false]
    have hiff : ((y = p ∧ y * evalLetter gen l = q) ∨ (y = q ∧ y * evalLetter gen l = p)) ↔
        ((y * evalLetter gen l = p ∧ y = q) ∨ (y * evalLetter gen l = q ∧ y = p)) := by tauto
    simp only [decide_eq_decide.mpr hiff, Bool.xor_self]
  rw [hcancel, Bool.false_xor]

private lemma edgeParity_eq_false_of_not_mem (p q x : G) (w : Word S)
    (h : p ∉ walkVertices gen x w) : edgeParity gen p q x w = false := by
  induction w generalizing x with
  | nil => rfl
  | cons l ls ih =>
    simp only [walkVertices, List.mem_cons, not_or] at h
    have hnext : p ≠ x * evalLetter gen l := by
      intro heq
      exact h.2 (heq ▸ start_mem_walkVertices gen _ ls)
    have hhit : ¬((x = p ∧ x * evalLetter gen l = q) ∨ (x = q ∧ x * evalLetter gen l = p)) := by
      rintro (⟨rfl, _⟩ | ⟨_, h2⟩)
      · exact h.1 rfl
      · exact hnext h2.symm
    simp only [edgeParity, decide_eq_false hhit, Bool.false_xor]
    exact ih (x * evalLetter gen l) h.2

private lemma geodesic_edgeParity_true
    {x y : G} {w : Word S} (hg : IsGeodesic gen x y w) {t : ℕ} (ht0 : 0 < t) (ht : t < w.length) :
    edgeParity gen (x * evalWord gen (w.take t))
      (x * evalWord gen (w.take (t - 1))) x w = true := by
  set p := x * evalWord gen (w.take t)
  set q := x * evalWord gen (w.take (t - 1))
  have hsplit : w = w.take (t - 1) ++ [w[t - 1]] ++ w.drop t := by
    have h1 : w = w.take t ++ w.drop t := (List.take_append_drop t w).symm
    have h2 : w.take t = w.take (t - 1) ++ [w[t - 1]] := by
      have ht1 : t - 1 + 1 = t := by omega
      conv_lhs => rw [← ht1]
      rw [List.take_succ_eq_append_getElem (by omega)]
    conv_lhs => rw [h1, h2]
  have h1 : p ∉ walkVertices gen x (w.take (t - 1)) := by
    rw [mem_walkVertices_iff]
    rintro ⟨i, hi, heq⟩
    have hi' : i ≤ t - 1 := by simp [List.length_take] at hi; omega
    rw [List.take_take, Nat.min_eq_left hi'] at heq
    have hd := geodesic_dist_take gen hg (i := i) (j := t) (by omega) (by omega)
    rw [← heq, wordDist_self] at hd
    omega
  have hstep : q * evalLetter gen w[t - 1] = p := by
    have h2 : w.take t = w.take (t - 1) ++ [w[t - 1]] := by
      have ht1 : t - 1 + 1 = t := by omega
      conv_lhs => rw [← ht1]
      rw [List.take_succ_eq_append_getElem (by omega)]
    simp only [p, q, h2, evalWord_append, evalWord_cons, evalWord_nil, mul_one, mul_assoc]
  have hdrop : w.drop t = w[t] :: w.drop (t + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
  have hnext_ne : p * evalLetter gen w[t] ≠ q := by
    have h2 : w.take (t + 1) = w.take t ++ [w[t]] := List.take_succ_eq_append_getElem (by omega)
    have hpt : p * evalLetter gen w[t] = x * evalWord gen (w.take (t + 1)) := by
      simp only [p, h2, evalWord_append, evalWord_cons, evalWord_nil, mul_one, mul_assoc]
    intro heq
    rw [hpt] at heq
    have hd := geodesic_dist_take gen hg (i := t - 1) (j := t + 1) (by omega) (by omega)
    change wordDist gen q (x * evalWord gen (w.take (t + 1))) = _ at hd
    rw [heq, wordDist_self] at hd
    omega
  have htail : p ∉ walkVertices gen (p * evalLetter gen w[t]) (w.drop (t + 1)) := by
    have h2 : w.take (t + 1) = w.take t ++ [w[t]] := List.take_succ_eq_append_getElem (by omega)
    have hpt : p * evalLetter gen w[t] = x * evalWord gen (w.take (t + 1)) := by
      simp only [p, h2, evalWord_append, evalWord_cons, evalWord_nil, mul_one, mul_assoc]
    rw [hpt, mem_walkVertices_iff]
    rintro ⟨k, hk, heq⟩
    have hk' : k ≤ w.length - (t + 1) := by simpa [List.length_drop] using hk
    have htk : w.take (t + 1) ++ (w.drop (t + 1)).take k = w.take (t + 1 + k) := by
      have : w.take (t + 1 + k) =
          (w.take (t + 1 + k)).take (t + 1) ++ (w.take (t + 1 + k)).drop (t + 1) :=
        (List.take_append_drop (t + 1) _).symm
      rw [this, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take]
      simp
    rw [mul_assoc, ← evalWord_append, htk] at heq
    have hd := geodesic_dist_take gen hg (i := t) (j := t + 1 + k) (by omega) (by omega)
    rw [← heq, wordDist_self] at hd
    omega
  have htail0 := edgeParity_eq_false_of_not_mem gen p q (p * evalLetter gen w[t])
    (w.drop (t + 1)) htail
  have hdrop0 : edgeParity gen p q p (w.drop t) = false := by
    rw [hdrop, edgeParity, htail0, Bool.xor_false]
    have hqp : p ≠ q := by
      intro heq
      have hd := geodesic_dist_take gen hg (i := t - 1) (j := t) (by omega) (by omega)
      change wordDist gen q p = _ at hd
      rw [heq, wordDist_self] at hd
      omega
    have hno :
        ¬((p = p ∧ p * evalLetter gen w[t] = q) ∨ (p = q ∧ p * evalLetter gen w[t] = p)) := by
      rintro (⟨_, h2⟩ | ⟨h2, _⟩)
      · exact hnext_ne h2
      · exact hqp h2
    exact decide_eq_false hno
  conv_lhs => rw [hsplit]
  rw [List.append_assoc, edgeParity_append, edgeParity_eq_false_of_not_mem gen p q x _ h1,
    Bool.false_xor, edgeParity_append]
  have hev1 : x * evalWord gen (w.take (t - 1)) * evalWord gen [w[t - 1]] = p := by
    simpa [q, evalWord_cons, evalWord_nil] using hstep
  rw [hev1, hdrop0, Bool.xor_false]
  simp [edgeParity, q, hstep]

private lemma free_reduce_exists (p q x : G) (w : Word S) :
    ∃ w' : Word S, IsFreelyReduced w' ∧ evalWord gen w' = evalWord gen w ∧
      (∀ l ∈ w', l ∈ w) ∧ edgeParity gen p q x w' = edgeParity gen p q x w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hred : IsFreelyReduced w
    · exact ⟨w, hred, rfl, fun _ h => h, rfl⟩
    · simp only [IsFreelyReduced, not_forall, not_ne_iff] at hred
      rcases hred with ⟨pre, suf, l, rfl⟩
      have hlt : (pre ++ suf).length < n := by
        rw [← hn]; simp [List.length_append]
      rcases ih (pre ++ suf).length hlt (pre ++ suf) rfl with ⟨w', hred', hev', hsub', hpar'⟩
      refine ⟨w', hred', ?_, ?_, ?_⟩
      · rw [hev']
        simp [evalWord_append, evalWord_cons, evalLetter_invLetter]
      · intro a ha
        have hmem := hsub' a ha
        simp only [List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
      · rw [hpar', edgeParity_freeCancel]

private lemma dehn_le_one_hyperbolic (R : Finset (Word S × Word S)) (m : ℕ)
    (hD : IsDehnPresentation gen R m) (hm : m ≤ 1) :
    IsDeltaHyperbolic gen (15 * (m : ℝ) ^ 2) := by
  rcases hD with ⟨hgen, hR, hDehn⟩
  intro a b c α β γ hα hβ hγ p hp
  by_cases hmem : p ∈ walkVertices gen c β ∨ p ∈ walkVertices gen a γ
  · refine ⟨p, hmem, ?_⟩
    rw [wordDist_self]
    simp only [Nat.cast_zero]
    positivity
  · exfalso
    push Not at hmem
    rcases (mem_walkVertices_iff gen b α p).mp hp with ⟨t, ht, rfl⟩
    have ht0 : 0 < t := by
      by_contra h0
      have : t = 0 := by omega
      subst this
      have hb : b * evalWord gen (α.take 0) = b := by simp [evalWord_nil]
      rw [hb, ← hγ.1] at hmem
      exact hmem.2 (end_mem_walkVertices gen a γ)
    have htl : t < α.length := by
      by_contra h0
      have : t = α.length := by omega
      subst this
      have hc : b * evalWord gen (α.take α.length) = c := by simpa using hα.1
      rw [hc] at hmem
      exact hmem.1 (start_mem_walkVertices gen c β)
    set q := b * evalWord gen (α.take (t - 1))
    set W := α ++ β ++ γ
    have hW1 : evalWord gen W = 1 := by
      have h1 : b * evalWord gen W = b := by
        simp only [W, evalWord_append, ← mul_assoc, hα.1, hβ.1, hγ.1]
      exact mul_left_cancel (a := b) (by simpa using h1)
    rcases free_reduce_exists gen (b * evalWord gen (α.take t)) q b W with
      ⟨w', hred', hev', hsub', hpar'⟩
    rw [hW1] at hev'
    have hw'nil : w' = [] := by
      by_contra hne
      rcases hDehn w' hne hred' hev' with ⟨⟨u, v⟩, huvR, hinf⟩
      rcases hR ⟨u, v⟩ huvR with ⟨huv_eq, huv_lt, huv_sum⟩
      dsimp only at huv_eq huv_lt huv_sum
      have hu1 : u.length = 1 := by omega
      have hv0 : v.length = 0 := by omega
      have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hv0
      rcases List.length_eq_one_iff.mp hu1 with ⟨l, rfl⟩
      subst hv_nil
      have hl1 : evalLetter gen l = 1 := by simpa [evalWord_cons, evalWord_nil] using huv_eq
      rcases hinf with ⟨s₁, s₂, hs⟩
      have hl_w' : l ∈ w' := by rw [← hs]; simp
      have hl_W : l ∈ W := hsub' l hl_w'
      simp only [W, List.mem_append] at hl_W
      rcases hl_W with (h1 | h2) | h3
      · exact geodesic_evalLetter_ne_one gen hα h1 hl1
      · exact geodesic_evalLetter_ne_one gen hβ h2 hl1
      · exact geodesic_evalLetter_ne_one gen hγ h3 hl1
    subst hw'nil
    have hparW : edgeParity gen (b * evalWord gen (α.take t)) q b W = true := by
      simp only [W, edgeParity_append, evalWord_append, ← mul_assoc, hα.1, hβ.1]
      rw [geodesic_edgeParity_true gen hα ht0 htl,
        edgeParity_eq_false_of_not_mem gen _ _ c β hmem.1,
        edgeParity_eq_false_of_not_mem gen _ _ a γ hmem.2]
      rfl
    rw [hparW] at hpar'
    simp [edgeParity] at hpar'

end CaseLeOne

section ClosedLoopBound

variable {G S : Type*} [Group G] (gen : S → G)

private structure DehnStep (m : ℕ) where
  pre : Word S
  u : Word S
  v : Word S
  suf : Word S
  heval : evalWord gen u = evalWord gen v
  hshort : v.length < u.length
  hlen : u.length + v.length ≤ m

private def RedChain {m : ℕ} : Word S → List (DehnStep gen m) → Word S → Prop
  | w, [], w' => w = w'
  | w, st :: rest, w' => w = st.pre ++ st.u ++ st.suf ∧ RedChain (st.pre ++ st.v ++ st.suf) rest w'

private lemma exists_dehn_reduction {R : Finset (Word S × Word S)} {m : ℕ}
    (hD : IsDehnPresentation gen R m) (hm : 2 ≤ m) {w : Word S} (hw : evalWord gen w = 1) :
    ∃ steps : List (DehnStep gen m), steps.length ≤ w.length ∧ RedChain gen w steps [] := by
  rcases hD with ⟨_, hR, hDehn⟩
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hnil : w = []
    · exact ⟨[], by simp, hnil⟩
    · by_cases hred : IsFreelyReduced w
      · rcases hDehn w hnil hred hw with ⟨⟨u, v⟩, huvR, pre, suf, rfl⟩
        rcases hR ⟨u, v⟩ huvR with ⟨huv_eq, huv_lt, huv_sum⟩
        let st : DehnStep gen m := ⟨pre, u, v, suf, huv_eq, huv_lt, huv_sum⟩
        set w1 := pre ++ v ++ suf
        have hlt : w1.length < n := by
          rw [← hn]; simp [w1, List.length_append]; omega
        have hw1 : evalWord gen w1 = 1 := by
          simpa [w1, evalWord_append, huv_eq] using hw
        rcases ih w1.length hlt hw1 rfl with ⟨rest, hlen_r, hch⟩
        refine ⟨st :: rest, ?_, ⟨rfl, hch⟩⟩
        simp only [List.length_cons]
        omega
      · simp only [IsFreelyReduced, not_forall, not_ne_iff] at hred
        rcases hred with ⟨pre, suf, l, rfl⟩
        have hcancel : evalWord gen [l, invLetter l] = evalWord gen ([] : Word S) := by
          simp [evalWord_cons, evalWord_nil, evalLetter_invLetter]
        let st : DehnStep gen m := ⟨pre, [l, invLetter l], [], suf, hcancel, by simp, by simpa⟩
        set w1 := pre ++ [] ++ suf
        have hlt : w1.length < n := by
          rw [← hn]; simp [w1, List.length_append]
        have hw1 : evalWord gen w1 = 1 := by
          simp only [evalWord_append, evalWord_cons, evalWord_nil, evalLetter_invLetter,
            mul_inv_cancel_left] at hw
          simpa [w1, evalWord_append, evalWord_nil] using hw
        rcases ih w1.length hlt hw1 rfl with ⟨rest, hlen_r, hch⟩
        refine ⟨st :: rest, ?_, ⟨rfl, hch⟩⟩
        simp only [List.length_cons]
        omega

private def stepVerts {m : ℕ} (g0 : G) (st : DehnStep gen m) : Set G :=
  { z | z ∈ walkVertices gen (g0 * evalWord gen st.pre) st.u ∨
        z ∈ walkVertices gen (g0 * evalWord gen st.pre) st.v }

private lemma closed_walk_diam (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (x : G) (w : Word S) (hw : evalWord gen w = 1) {z₁ z₂ : G}
    (hz₁ : z₁ ∈ walkVertices gen x w) (hz₂ : z₂ ∈ walkVertices gen x w) :
    wordDist gen z₁ z₂ ≤ w.length / 2 := by
  rw [mem_walkVertices_iff] at hz₁ hz₂
  rcases hz₁ with ⟨i, hi, rfl⟩
  rcases hz₂ with ⟨j, hj, rfl⟩
  suffices h : ∀ a b : ℕ, a ≤ b → b ≤ w.length →
      wordDist gen (x * evalWord gen (w.take a)) (x * evalWord gen (w.take b)) ≤ w.length / 2 by
    by_cases hij : i ≤ j
    · exact h i j hij hj
    · rw [wordDist_symm gen hgen]
      exact h j i (by omega) hi
  intro a b hab hb
  have h1 : x * evalWord gen (w.take a) * evalWord gen ((w.drop a).take (b - a)) =
      x * evalWord gen (w.take b) := by
    have hsp : w.take a ++ (w.drop a).take (b - a) = w.take b := by
      have := (List.take_append_drop a (w.take b)).symm
      rw [this, List.take_take, Nat.min_eq_left hab, List.drop_take]
    rw [mul_assoc, ← evalWord_append, hsp]
  have hd1 : wordDist gen (x * evalWord gen (w.take a)) (x * evalWord gen (w.take b)) ≤ b - a := by
    calc wordDist gen _ _ ≤ ((w.drop a).take (b - a)).length := wordDist_le_of_eq gen h1
      _ = b - a := by simp [List.length_take, List.length_drop]; omega
  have h2 : x * evalWord gen (w.take b) * evalWord gen (w.drop b ++ w.take a) =
      x * evalWord gen (w.take a) := by
    calc x * evalWord gen (w.take b) * evalWord gen (w.drop b ++ w.take a)
        = x * (evalWord gen (w.take b) * evalWord gen (w.drop b)) * evalWord gen (w.take a) := by
          rw [evalWord_append]; group
      _ = x * evalWord gen (w.take b ++ w.drop b) * evalWord gen (w.take a) := by
          rw [evalWord_append]
      _ = x * evalWord gen (w.take a) := by rw [List.take_append_drop, hw, mul_one]
  have hd2 : wordDist gen (x * evalWord gen (w.take a)) (x * evalWord gen (w.take b)) ≤
      w.length - (b - a) := by
    rw [wordDist_symm gen hgen]
    calc wordDist gen _ _ ≤ (w.drop b ++ w.take a).length := wordDist_le_of_eq gen h2
      _ = w.length - (b - a) := by
        simp [List.length_append, List.length_drop, List.length_take]; omega
  omega

private lemma stepVerts_diam (hgen : Subgroup.closure (Set.range gen) = ⊤) {m : ℕ}
    (g0 : G) (st : DehnStep gen m) {z₁ z₂ : G}
    (hz₁ : z₁ ∈ stepVerts gen g0 st) (hz₂ : z₂ ∈ stepVerts gen g0 st) :
    wordDist gen z₁ z₂ ≤ m / 2 := by
  set x := g0 * evalWord gen st.pre
  set loop := st.u ++ invWord st.v
  have hloop : evalWord gen loop = 1 := by
    simp [loop, evalWord_append, evalWord_invWord, st.heval]
  have hmem : ∀ z ∈ stepVerts gen g0 st, z ∈ walkVertices gen x loop := by
    intro z hz
    rw [mem_walkVertices_append]
    rcases hz with h1 | h2
    · exact Or.inl h1
    · right
      rw [st.heval, mem_walkVertices_invWord]
      exact h2
  calc wordDist gen z₁ z₂ ≤ loop.length / 2 :=
        closed_walk_diam gen hgen x loop hloop (hmem z₁ hz₁) (hmem z₂ hz₂)
    _ ≤ m / 2 := Nat.div_le_div_right (by simpa [loop, invWord_length] using st.hlen)

private def crossCount (B C : Set G) (x : G) : Word S → Bool
  | [] => false
  | l :: ls =>
    let y := x * evalLetter gen l
    let hit := decide ((x ∈ C ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ C))
    xor hit (crossCount B C y ls)

private lemma crossCount_append (B C : Set G) (x : G) (w₁ w₂ : Word S) :
    crossCount gen B C x (w₁ ++ w₂) =
      xor (crossCount gen B C x w₁) (crossCount gen B C (x * evalWord gen w₁) w₂) := by
  induction w₁ generalizing x with
  | nil => simp [crossCount, evalWord_nil]
  | cons l ls ih =>
    simp only [List.cons_append, crossCount, evalWord_cons, ← mul_assoc]
    rw [ih (x * evalLetter gen l), Bool.xor_assoc]

private lemma crossCount_invWord (B C : Set G) (x : G) (w : Word S) :
    crossCount gen B C (x * evalWord gen w) (invWord w) = crossCount gen B C x w := by
  induction w generalizing x with
  | nil => simp [invWord_nil, evalWord_nil, crossCount]
  | cons l ls ih =>
    rw [invWord_cons, crossCount_append, evalWord_cons, ← mul_assoc, ih (x * evalLetter gen l)]
    have hback : x * evalLetter gen l * evalWord gen ls * evalWord gen (invWord ls) =
        x * evalLetter gen l := by
      rw [evalWord_invWord, mul_inv_cancel_right]
    rw [hback, crossCount, Bool.xor_comm]
    congr 1
    simp only [crossCount, evalLetter_invLetter, mul_inv_cancel_right, Bool.xor_false]
    have hiff : ((x * evalLetter gen l ∈ C ∧ x ∉ B) ∨ (x * evalLetter gen l ∉ B ∧ x ∈ C)) ↔
        ((x ∈ C ∧ x * evalLetter gen l ∉ B) ∨ (x ∉ B ∧ x * evalLetter gen l ∈ C)) := by tauto
    exact decide_eq_decide.mpr hiff

private lemma crossCount_eq_false_of_disjoint (B C : Set G) (x : G) (w : Word S)
    (h : ∀ v ∈ walkVertices gen x w, v ∉ C) : crossCount gen B C x w = false := by
  induction w generalizing x with
  | nil => rfl
  | cons l ls ih =>
    have hx : x ∉ C := h x (start_mem_walkVertices gen x (l :: ls))
    have hy : x * evalLetter gen l ∉ C :=
      h _ (List.mem_cons_of_mem x (start_mem_walkVertices gen _ ls))
    have hno : ¬((x ∈ C ∧ x * evalLetter gen l ∉ B) ∨ (x ∉ B ∧ x * evalLetter gen l ∈ C)) := by
      tauto
    simp only [crossCount, decide_eq_false hno, Bool.false_xor]
    exact ih (x * evalLetter gen l) (fun v hv => h v (List.mem_cons_of_mem x hv))

private lemma crossCount_eq_false_of_subset_B (B C : Set G) (x : G) (w : Word S)
    (h : ∀ v ∈ walkVertices gen x w, v ∈ B) : crossCount gen B C x w = false := by
  induction w generalizing x with
  | nil => rfl
  | cons l ls ih =>
    have hx : x ∈ B := h x (start_mem_walkVertices gen x (l :: ls))
    have hy : x * evalLetter gen l ∈ B :=
      h _ (List.mem_cons_of_mem x (start_mem_walkVertices gen _ ls))
    have hno : ¬((x ∈ C ∧ x * evalLetter gen l ∉ B) ∨ (x ∉ B ∧ x * evalLetter gen l ∈ C)) := by
      tauto
    simp only [crossCount, decide_eq_false hno, Bool.false_xor]
    exact ih (x * evalLetter gen l) (fun v hv => h v (List.mem_cons_of_mem x hv))

private lemma crossCount_closed_eq_false (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (p : G) (r : ℕ) (C : Set G) (hC : ∀ z ∈ C, wordDist gen p z = r)
    (x : G) (w : Word S) (hw : evalWord gen w = 1)
    (hcov : ∀ v ∈ walkVertices gen x w, wordDist gen p v = r → v ∈ C) :
    crossCount gen { z | wordDist gen p z ≤ r } C x w = false := by
  set B : Set G := { z | wordDist gen p z ≤ r }
  suffices htel : ∀ (y : G) (u : Word S),
      (∀ v ∈ walkVertices gen y u, wordDist gen p v = r → v ∈ C) →
      crossCount gen B C y u = xor (decide (y ∈ B)) (decide (y * evalWord gen u ∈ B)) by
    rw [htel x w hcov, hw, mul_one, Bool.xor_self]
  intro y u hu
  induction u generalizing y with
  | nil => simp [crossCount, evalWord_nil]
  | cons l ls ih =>
    set y' := y * evalLetter gen l
    have hy_mem : y ∈ walkVertices gen y (l :: ls) := start_mem_walkVertices gen y _
    have hy'_mem : y' ∈ walkVertices gen y (l :: ls) :=
      List.mem_cons_of_mem y (start_mem_walkVertices gen y' ls)
    have hstep1 : wordDist gen y y' ≤ 1 := wordDist_step_le_one gen y l
    have hstep2 : wordDist gen y' y ≤ 1 := by rw [wordDist_symm gen hgen]; exact hstep1
    have htri1 := wordDist_triangle gen hgen p y y'
    have htri2 := wordDist_triangle gen hgen p y' y
    have hiff : ((y ∈ C ∧ y' ∉ B) ∨ (y ∉ B ∧ y' ∈ C)) ↔ ((y ∈ B) ≠ (y' ∈ B)) := by
      constructor
      · rintro (⟨hyC, hy'nB⟩ | ⟨hynB, hy'C⟩)
        · have hyB : y ∈ B := le_of_eq (hC y hyC)
          intro heq; exact hy'nB (heq ▸ hyB)
        · have hy'B : y' ∈ B := le_of_eq (hC y' hy'C)
          intro heq; exact hynB (heq.symm ▸ hy'B)
      · intro hne
        by_cases hyB : y ∈ B
        · have hy'nB : y' ∉ B := fun h => hne (propext (iff_of_true hyB h))
          have hdy : wordDist gen p y = r := by
            simp only [B, Set.mem_ofPred_eq] at hyB hy'nB; omega
          exact Or.inl ⟨hu y hy_mem hdy, hy'nB⟩
        · have hy'B : y' ∈ B := by
            by_contra hy'nB; exact hne (propext (iff_of_false hyB hy'nB))
          have hdy' : wordDist gen p y' = r := by
            simp only [B, Set.mem_ofPred_eq] at hyB hy'B; omega
          exact Or.inr ⟨hyB, hu y' hy'_mem hdy'⟩
    simp only [crossCount, evalWord_cons, ← mul_assoc]
    rw [ih y' (fun v hv => hu v (List.mem_cons_of_mem y hv))]
    have hstep_dec :
        ∀ (inst : Decidable ((y ∈ C ∧ y * evalLetter gen l ∉ B) ∨
          (y ∉ B ∧ y * evalLetter gen l ∈ C))),
        @decide _ inst = xor (decide (y ∈ B)) (decide (y' ∈ B)) := by
      intro inst
      by_cases h1 : y ∈ B <;> by_cases h2 : y' ∈ B
      · have hno : ¬((y ∈ C ∧ y' ∉ B) ∨ (y ∉ B ∧ y' ∈ C)) := fun h =>
          hiff.mp h (propext (iff_of_true h1 h2))
        rw [@decide_eq_false _ inst hno]
        simp [h1, h2]
      · have hyes : (y ∈ C ∧ y' ∉ B) ∨ (y ∉ B ∧ y' ∈ C) :=
          hiff.mpr (fun heq => h2 (heq ▸ h1))
        rw [@decide_eq_true _ inst hyes]
        simp [h1, h2]
      · have hyes : (y ∈ C ∧ y' ∉ B) ∨ (y ∉ B ∧ y' ∈ C) :=
          hiff.mpr (fun heq => h1 (heq.symm ▸ h2))
        rw [@decide_eq_true _ inst hyes]
        simp [h1, h2]
      · have hno : ¬((y ∈ C ∧ y' ∉ B) ∨ (y ∉ B ∧ y' ∈ C)) := fun h =>
          hiff.mp h (propext (iff_of_false h1 h2))
        rw [@decide_eq_false _ inst hno]
        simp [h1, h2]
    rw [hstep_dec _]
    cases decide (y ∈ B) <;> cases decide (y' ∈ B) <;>
      cases decide (y' * evalWord gen ls ∈ B) <;> rfl

private def IsChain {ι : Type*} (V : ι → Set G) : G → List ι → G → Prop
  | a, [], b => a = b
  | a, i :: rest, b => ∃ c : G, a ∈ V i ∧ c ∈ V i ∧ IsChain V c rest b

omit [Group G] in
private lemma isChain_append {ι : Type*} (V : ι → Set G) (a b : G) (L₁ L₂ : List ι) :
    IsChain V a (L₁ ++ L₂) b ↔ ∃ c : G, IsChain V a L₁ c ∧ IsChain V c L₂ b := by
  induction L₁ generalizing a with
  | nil => simp [IsChain]
  | cons i rest ih =>
    simp only [List.cons_append, IsChain]
    constructor
    · rintro ⟨c, ha, hc, hrest⟩
      rcases (ih c).mp hrest with ⟨d, h1, h2⟩
      exact ⟨d, ⟨c, ha, hc, h1⟩, h2⟩
    · rintro ⟨d, ⟨c, ha, hc, h1⟩, h2⟩
      exact ⟨c, ha, hc, (ih c).mpr ⟨d, h1, h2⟩⟩

private lemma isChain_dist (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {ι : Type*} (V : ι → Set G) (h : ℕ)
    (hdiam : ∀ i, ∀ a ∈ V i, ∀ b ∈ V i, wordDist gen a b ≤ h)
    {a b : G} {L : List ι} (hch : IsChain V a L b) :
    wordDist gen a b ≤ L.length * h := by
  induction L generalizing a with
  | nil =>
    have : a = b := hch
    subst this
    simp [wordDist_self]
  | cons i rest ih =>
    rcases hch with ⟨c, ha, hc, hrest⟩
    calc wordDist gen a b ≤ wordDist gen a c + wordDist gen c b :=
          wordDist_triangle gen hgen a c b
      _ ≤ h + rest.length * h := Nat.add_le_add (hdiam i a ha c hc) (ih hrest)
      _ = (i :: rest).length * h := by simp [Nat.succ_mul, Nat.add_comm]

private lemma chain_dist_le_card (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {ι : Type*} (V : ι → Set G) (h : ℕ)
    (hdiam : ∀ i, ∀ a ∈ V i, ∀ b ∈ V i, wordDist gen a b ≤ h)
    (Sset : Finset ι) {a b : G}
    (hreach : Relation.ReflTransGen (fun x y => ∃ i ∈ Sset, x ∈ V i ∧ y ∈ V i) a b) :
    wordDist gen a b ≤ Sset.card * h := by
  have hex : ∃ L : List ι, (∀ i ∈ L, i ∈ Sset) ∧ IsChain V a L b := by
    induction hreach with
    | refl => exact ⟨[], by simp, rfl⟩
    | @tail y z _ hstep ih =>
      rcases ih with ⟨L, hLS, hch⟩
      rcases hstep with ⟨i, hiS, hyi, hzi⟩
      refine ⟨L ++ [i], ?_, (isChain_append V a z L [i]).mpr ⟨y, hch, ⟨z, hyi, hzi, rfl⟩⟩⟩
      intro t ht
      simp only [List.mem_append, List.mem_singleton] at ht
      rcases ht with h1 | rfl
      · exact hLS t h1
      · exact hiS
  have hne : { n : ℕ | ∃ L : List ι, L.length = n ∧ (∀ i ∈ L, i ∈ Sset) ∧
      IsChain V a L b }.Nonempty := by
    rcases hex with ⟨L, hLS, hch⟩
    exact ⟨L.length, L, rfl, hLS, hch⟩
  rcases Nat.sInf_mem hne with ⟨L, hLmin, hLS, hch⟩
  have hnodup : L.Nodup := by
    by_contra hdup
    have hsplit : ∃ (L₁ L₂ L₃ : List ι) (i : ι), L = L₁ ++ [i] ++ L₂ ++ [i] ++ L₃ := by
      clear hLmin hLS hch hne hex hreach
      induction L with
      | nil => exact absurd List.nodup_nil hdup
      | cons x xs ih =>
        rw [List.nodup_cons] at hdup
        by_cases hx : x ∈ xs
        · rcases List.append_of_mem hx with ⟨p, s, rfl⟩
          exact ⟨[], p, s, x, by simp⟩
        · have hxs : ¬ xs.Nodup := fun h => hdup ⟨hx, h⟩
          rcases ih hxs with ⟨L₁, L₂, L₃, i, rfl⟩
          exact ⟨x :: L₁, L₂, L₃, i, by simp [List.cons_append]⟩
    rcases hsplit with ⟨L₁, L₂, L₃, i, hLeq⟩
    rw [hLeq] at hch
    simp only [List.append_assoc] at hch
    rcases (isChain_append V a b L₁ _).mp hch with ⟨c₁, hch₁, hrest₁⟩
    rcases hrest₁ with ⟨_, hc₁i, _, hrest₂⟩
    rcases (isChain_append V _ b L₂ _).mp hrest₂ with ⟨_, _, hrest₃⟩
    rcases hrest₃ with ⟨c₂, _, hc₂i, hch₃⟩
    set L' := L₁ ++ [i] ++ L₃
    have hch' : IsChain V a L' b := by
      rw [show L' = L₁ ++ (i :: L₃) by simp [L', List.append_assoc]]
      exact (isChain_append V a b L₁ (i :: L₃)).mpr ⟨c₁, hch₁, ⟨c₂, hc₁i, hc₂i, hch₃⟩⟩
    have hL'S : ∀ t ∈ L', t ∈ Sset := by
      intro t ht
      apply hLS t
      rw [hLeq]
      simp only [L', List.mem_append, List.mem_singleton] at ht ⊢
      tauto
    have hle := Nat.sInf_le (s := { n : ℕ | ∃ L : List ι, L.length = n ∧ (∀ i ∈ L, i ∈ Sset) ∧
      IsChain V a L b }) ⟨L', rfl, hL'S, hch'⟩
    have hlt : L'.length < L.length := by
      rw [hLeq]; simp [L', List.length_append]
    change L.length = sInf _ at hLmin
    omega
  have hcard : L.length ≤ Sset.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card (fun x hx => hLS x (List.mem_toFinset.mp hx))
  exact le_trans (isChain_dist gen hgen V h hdiam hch) (Nat.mul_le_mul_right h hcard)

private lemma closed_loop_bound {R : Finset (Word S × Word S)} {m : ℕ}
    (hD : IsDehnPresentation gen R m) (hm : 2 ≤ m)
    {g0 g1 p : G} {α0 β0 : Word S} {t_p D : ℕ}
    (hα0 : IsGeodesic gen g0 g1 α0)
    (hloop : evalWord gen (α0 ++ β0) = 1)
    (htp : t_p ≤ α0.length)
    (hp : p = g0 * evalWord gen (α0.take t_p))
    (hβ0 : ∀ v ∈ walkVertices gen g1 β0, D ≤ wordDist gen p v) :
    let h := m / 2
    let K := (D - 1) / (h + 1)
    (h + 1) * K * (K + 1) ≤ h * (α0 ++ β0).length := by
  intro h K
  have hgen := hD.1
  have hh_pos : 1 ≤ h := by omega
  rcases exists_dehn_reduction gen hD hm hloop with ⟨steps, hsteps_len, hchain⟩
  let S_of (r : ℕ) : Finset (Fin steps.length) :=
    Finset.univ.filter (fun idx => ∃ v ∈ stepVerts gen g0 steps[idx.1], wordDist gen p v = r)
  -- Key per-radius lower bound: 2 * r ≤ (S_of r).card * h for 0 < r < D
  have hSr : ∀ r : ℕ, 0 < r → r < D → 2 * r ≤ (S_of r).card * h := by
    intro r hr0 hrD
    have hdg0 : D ≤ wordDist gen p g0 := by
      have hg0_end : g1 * evalWord gen β0 = g0 := by
        have h1 : g0 * evalWord gen (α0 ++ β0) = g0 := by rw [hloop, mul_one]
        rwa [evalWord_append, ← mul_assoc, hα0.1] at h1
      rw [← hg0_end]
      exact hβ0 _ (end_mem_walkVertices gen g1 β0)
    have hdg1 : D ≤ wordDist gen p g1 := hβ0 g1 (start_mem_walkVertices gen g1 β0)
    have htp_ge : r + 1 ≤ t_p := by
      have hd := geodesic_dist_take gen hα0 (i := 0) (j := t_p) (Nat.zero_le _) htp
      simp only [List.take_zero, evalWord_nil, mul_one, Nat.sub_zero, ← hp] at hd
      rw [wordDist_symm gen hgen] at hd
      omega
    have htp_le : t_p + r + 1 ≤ α0.length := by
      have hd := geodesic_dist_take gen hα0 (i := t_p) (j := α0.length) htp le_rfl
      simp only [List.take_length, hα0.1, ← hp] at hd
      omega
    set a_r := g0 * evalWord gen (α0.take (t_p - r))
    set b_r := g0 * evalWord gen (α0.take (t_p + r))
    have hda : wordDist gen p a_r = r := by
      rw [wordDist_symm gen hgen, hp]
      have := geodesic_dist_take gen hα0 (i := t_p - r) (j := t_p) (by omega) htp
      simpa [a_r, Nat.sub_sub_self (by omega : r ≤ t_p)] using this
    have hdb : wordDist gen p b_r = r := by
      rw [hp]
      have := geodesic_dist_take gen hα0 (i := t_p) (j := t_p + r) (by omega) (by omega)
      simpa [b_r] using this
    have hdab : wordDist gen a_r b_r = 2 * r := by
      have := geodesic_dist_take gen hα0 (i := t_p - r) (j := t_p + r) (by omega) (by omega)
      simpa [a_r, b_r, show t_p + r - (t_p - r) = 2 * r by omega] using this
    set B : Set G := { z | wordDist gen p z ≤ r }
    let rel : G → G → Prop := fun x y =>
      ∃ idx ∈ S_of r, x ∈ (stepVerts gen g0 steps[idx.1] ∩ { z | wordDist gen p z = r }) ∧
        y ∈ (stepVerts gen g0 steps[idx.1] ∩ { z | wordDist gen p z = r })
    set C : Set G := { z | wordDist gen p z = r ∧ Relation.ReflTransGen rel a_r z }
    have haC : a_r ∈ C := ⟨hda, Relation.ReflTransGen.refl⟩
    -- Prove b_r ∈ C by parity contradiction
    have hbC : b_r ∈ C := by
      by_contra hbnC
      -- Invariance of crossCount along RedChain
      have hinv : ∀ (L : List (DehnStep gen m)) (w : Word S),
          (∀ st ∈ L, ∃ idx : Fin steps.length, steps[idx.1] = st) →
          RedChain gen w L [] →
          crossCount gen B C g0 w = false := by
        intro L
        induction L with
        | nil =>
          intro w _ hch
          rw [hch]; rfl
        | cons st rest ih =>
          intro w hsub ⟨hw_eq, hch_rest⟩
          have hih := ih (st.pre ++ st.v ++ st.suf)
            (fun s hs => hsub s (List.mem_cons_of_mem st hs)) hch_rest
          rw [hw_eq, List.append_assoc, crossCount_append, crossCount_append]
          rw [List.append_assoc, crossCount_append, crossCount_append] at hih
          set x := g0 * evalWord gen st.pre
          have hstep_same : crossCount gen B C x st.u = crossCount gen B C x st.v := by
            suffices hloop0 : crossCount gen B C x (st.u ++ invWord st.v) = false by
              rw [crossCount_append, st.heval, crossCount_invWord] at hloop0
              cases h1 : crossCount gen B C x st.u <;>
                cases h2 : crossCount gen B C x st.v <;> simp_all
            rcases hsub st (List.mem_cons_self ..) with ⟨idx, hidx⟩
            by_cases htouch : ∃ y ∈ stepVerts gen g0 st, y ∈ C
            · rcases htouch with ⟨y, hyst, hyC⟩
              have hidxS : idx ∈ S_of r := by
                simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and, hidx]
                exact ⟨y, hyst, hyC.1⟩
              refine crossCount_closed_eq_false gen hgen p r C (fun _ hz => hz.1) x
                (st.u ++ invWord st.v)
                (by simp [evalWord_append, evalWord_invWord, st.heval]) ?_
              intro z hz hdz
              have hzst : z ∈ stepVerts gen g0 st := by
                rw [mem_walkVertices_append] at hz
                rcases hz with h1 | h2
                · exact Or.inl h1
                · rw [st.heval, mem_walkVertices_invWord] at h2
                  exact Or.inr h2
              refine ⟨hdz, Relation.ReflTransGen.tail hyC.2 ?_⟩
              exact ⟨idx, hidxS, ⟨hidx.symm ▸ hyst, hyC.1⟩, ⟨hidx.symm ▸ hzst, hdz⟩⟩
            · push Not at htouch
              refine crossCount_eq_false_of_disjoint gen B C x (st.u ++ invWord st.v) ?_
              intro z hz
              apply htouch z
              rw [mem_walkVertices_append] at hz
              rcases hz with h1 | h2
              · exact Or.inl h1
              · rw [st.heval, mem_walkVertices_invWord] at h2
                exact Or.inr h2
          rw [hstep_same, st.heval]
          exact hih
      have hcc0 : crossCount gen B C g0 (α0 ++ β0) = false :=
        hinv steps (α0 ++ β0)
          (fun st hst => by
            rcases List.mem_iff_getElem.mp hst with ⟨i, hi, rfl⟩
            exact ⟨⟨i, hi⟩, rfl⟩)
          hchain
      -- Compute crossCount B C g0 (α0 ++ β0) = true
      have hccβ : crossCount gen B C g1 β0 = false :=
        crossCount_eq_false_of_disjoint gen B C g1 β0 (fun v hv hvC => by
          have := hβ0 v hv; rw [hvC.1] at this; omega)
      -- Split α0 into 5 parts around t_p - r and t_p + r
      set k1 := t_p - r - 1
      set k2 := t_p - r
      set k3 := t_p + r
      set k4 := t_p + r + 1
      have hα_split : α0 =
          α0.take k1 ++ [α0[k1]] ++ (α0.drop k2).take (2 * r) ++ [α0[k3]] ++ α0.drop k4 := by
        have ha : α0.take k2 = α0.take k1 ++ [α0[k1]] := by
          have : k1 + 1 = k2 := by omega
          conv_lhs => rw [← this]
          exact List.take_succ_eq_append_getElem (by omega)
        have hb : α0.take k3 = α0.take k2 ++ (α0.drop k2).take (2 * r) := by
          have h1 := (List.take_append_drop k2 (α0.take k3)).symm
          rw [h1, List.take_take, Nat.min_eq_left (by omega : k2 ≤ k3), List.drop_take]
          have : k3 - k2 = 2 * r := by omega
          rw [this]
        have hc : α0.take k4 = α0.take k3 ++ [α0[k3]] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [← ha, ← hb, ← hc, List.take_append_drop]
      have hcc1 : crossCount gen B C g0 (α0.take k1) = false := by
        refine crossCount_eq_false_of_disjoint gen B C g0 (α0.take k1) ?_
        intro v hv hvC
        rw [mem_walkVertices_iff] at hv
        rcases hv with ⟨i, hi, rfl⟩
        have hi' : i ≤ k1 := by simp [List.length_take] at hi; omega
        rw [List.take_take, Nat.min_eq_left hi'] at hvC
        have hd := geodesic_dist_take gen hα0 (i := i) (j := t_p) (by omega) htp
        rw [wordDist_symm gen hgen, ← hp] at hd
        have := hvC.1; omega
      have hcc_in : crossCount gen B C (g0 * evalWord gen (α0.take k1)) [α0[k1]] = true := by
        have hk1_next : g0 * evalWord gen (α0.take k1) * evalLetter gen α0[k1] = a_r := by
          have ha : α0.take k2 = α0.take k1 ++ [α0[k1]] := by
            have : k1 + 1 = k2 := by omega
            conv_lhs => rw [← this]
            exact List.take_succ_eq_append_getElem (by omega)
          simp only [a_r, show t_p - r = k2 from rfl, ha, evalWord_append, evalWord_cons,
            evalWord_nil, mul_one, mul_assoc]
        have hdk1 : wordDist gen p (g0 * evalWord gen (α0.take k1)) = r + 1 := by
          rw [wordDist_symm gen hgen, hp]
          have := geodesic_dist_take gen hα0 (i := k1) (j := t_p) (by omega) htp
          omega
        simp only [crossCount, hk1_next, Bool.xor_false]
        exact decide_eq_true (Or.inr ⟨by simp [B, hdk1], haC⟩)
      have hcc2 : crossCount gen B C a_r ((α0.drop k2).take (2 * r)) = false := by
        refine crossCount_eq_false_of_subset_B gen B C a_r _ ?_
        intro v hv
        rw [mem_walkVertices_iff] at hv
        rcases hv with ⟨i, hi, rfl⟩
        have hi' : i ≤ 2 * r := by
          simp [List.length_take, List.length_drop] at hi; omega
        have htk : α0.take k2 ++ ((α0.drop k2).take (2 * r)).take i = α0.take (k2 + i) := by
          rw [List.take_take, Nat.min_eq_left hi']
          have := (List.take_append_drop k2 (α0.take (k2 + i))).symm
          rw [this, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take]
          simp
        simp only [a_r, show t_p - r = k2 from rfl, mul_assoc, ← evalWord_append, htk, B,
          Set.mem_ofPred_eq, hp]
        rw [geodesic_dist_abs gen hgen hα0 htp (by omega)]
        split_ifs <;> omega
      have hcc_out : crossCount gen B C b_r [α0[k3]] = false := by
        have hk3_next : b_r * evalLetter gen α0[k3] = g0 * evalWord gen (α0.take k4) := by
          have hc : α0.take k4 = α0.take k3 ++ [α0[k3]] :=
            List.take_succ_eq_append_getElem (by omega)
          simp only [b_r, show t_p + r = k3 from rfl, hc, evalWord_append, evalWord_cons,
            evalWord_nil, mul_one, mul_assoc]
        have hdk4 : wordDist gen p (g0 * evalWord gen (α0.take k4)) = r + 1 := by
          rw [hp]
          have := geodesic_dist_take gen hα0 (i := t_p) (j := k4) (by omega) (by omega)
          omega
        have hk4nC : g0 * evalWord gen (α0.take k4) ∉ C := fun h => by
          have := h.1; omega
        simp only [crossCount, hk3_next, Bool.xor_false]
        exact decide_eq_false (by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hbnC h1; exact hk4nC h2)
      have hcc3 : crossCount gen B C (g0 * evalWord gen (α0.take k4)) (α0.drop k4) = false := by
        refine crossCount_eq_false_of_disjoint gen B C _ _ ?_
        intro v hv hvC
        rw [mem_walkVertices_iff] at hv
        rcases hv with ⟨i, hi, rfl⟩
        have hi' : i ≤ α0.length - k4 := by simpa [List.length_drop] using hi
        have htk : α0.take k4 ++ (α0.drop k4).take i = α0.take (k4 + i) := by
          have := (List.take_append_drop k4 (α0.take (k4 + i))).symm
          rw [this, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take]
          simp
        rw [mul_assoc, ← evalWord_append, htk] at hvC
        have hd := geodesic_dist_take gen hα0 (i := t_p) (j := k4 + i) (by omega) (by omega)
        rw [← hp] at hd
        have := hvC.1; omega
      have hccα : crossCount gen B C g0 α0 = true := by
        have ha : α0.take k2 = α0.take k1 ++ [α0[k1]] := by
          have : k1 + 1 = k2 := by omega
          conv_lhs => rw [← this]
          exact List.take_succ_eq_append_getElem (by omega)
        have hb : α0.take k3 = α0.take k2 ++ (α0.drop k2).take (2 * r) := by
          have h1 := (List.take_append_drop k2 (α0.take k3)).symm
          rw [h1, List.take_take, Nat.min_eq_left (by omega : k2 ≤ k3), List.drop_take]
          have : k3 - k2 = 2 * r := by omega
          rw [this]
        have hc : α0.take k4 = α0.take k3 ++ [α0[k3]] :=
          List.take_succ_eq_append_getElem (by omega)
        conv_lhs => rw [hα_split]
        rw [crossCount_append, crossCount_append, crossCount_append, crossCount_append]
        have he1 : g0 * evalWord gen (α0.take k1 ++ [α0[k1]]) = a_r := by
          rw [← ha]
        have he2 : g0 * evalWord gen (α0.take k1 ++ [α0[k1]] ++ (α0.drop k2).take (2 * r)) =
            b_r := by
          rw [← ha, ← hb]
        have he3 : g0 * evalWord gen
            (α0.take k1 ++ [α0[k1]] ++ (α0.drop k2).take (2 * r) ++ [α0[k3]]) =
            g0 * evalWord gen (α0.take k4) := by
          rw [← ha, ← hb, ← hc]
        rw [he1, he2, he3, hcc1, hcc_in, hcc2, hcc_out, hcc3]
        rfl
      rw [crossCount_append, hα0.1, hccα, hccβ] at hcc0
      simp at hcc0
    -- Apply chain_dist_le_card
    have hle := chain_dist_le_card gen hgen
      (fun idx : Fin steps.length => stepVerts gen g0 steps[idx.1] ∩ { z | wordDist gen p z = r })
      h
      (fun idx a ha b hb => stepVerts_diam gen hgen g0 steps[idx.1] ha.1 hb.1)
      (S_of r) hbC.2
    rw [hdab] at hle
    exact hle
  -- Disjointness across radii r_k = k * (h + 1) for 1 ≤ k ≤ K
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) (fun k => S_of (k * (h + 1))) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (S_of (k₁ * (h + 1))) (S_of (k₂ * (h + 1)))
    rw [Finset.disjoint_left]
    intro idx h1 h2
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨v₁, hv₁, hd₁⟩
    rcases h2 with ⟨v₂, hv₂, hd₂⟩
    have hdiam := stepVerts_diam gen hgen g0 steps[idx.1] hv₁ hv₂
    have htri1 := wordDist_triangle gen hgen p v₁ v₂
    have htri2 := wordDist_triangle gen hgen p v₂ v₁
    rw [wordDist_symm gen hgen v₂ v₁] at htri2
    have hdiff : k₁ * (h + 1) + (h + 1) ≤ k₂ * (h + 1) ∨ k₂ * (h + 1) + (h + 1) ≤ k₁ * (h + 1) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; nlinarith
      · right; nlinarith
    omega
  have hsum_card : ∑ k ∈ Finset.Icc 1 K, (S_of (k * (h + 1))).card ≤ steps.length := by
    rw [← Finset.card_biUnion hdisj]
    calc ((Finset.Icc 1 K).biUnion (fun k => S_of (k * (h + 1)))).card
        ≤ (Finset.univ : Finset (Fin steps.length)).card := Finset.card_le_univ _
      _ = steps.length := Finset.card_fin steps.length
  have hsum_lb : (h + 1) * K * (K + 1) = ∑ k ∈ Finset.Icc 1 K, 2 * (k * (h + 1)) := by
    suffices ∀ n : ℕ, (h + 1) * n * (n + 1) = ∑ k ∈ Finset.Icc 1 n, 2 * (k * (h + 1)) from this K
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih]
      ring
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, 2 * (k * (h + 1)) ≤
      ∑ k ∈ Finset.Icc 1 K, (S_of (k * (h + 1))).card * h := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hk_pos : 0 < k * (h + 1) := Nat.mul_pos hk.1 (by omega)
    have hk_lt : k * (h + 1) < D := by
      have hKmul : K * (h + 1) ≤ D - 1 := Nat.div_mul_le_self (D - 1) (h + 1)
      have hDpos : 1 ≤ D := by
        by_contra hD0
        have : D = 0 := by omega
        have : K = 0 := by simp [K, this]
        omega
      have : k * (h + 1) ≤ K * (h + 1) := Nat.mul_le_mul_right (h + 1) hk.2
      omega
    exact hSr (k * (h + 1)) hk_pos hk_lt
  calc (h + 1) * K * (K + 1)
      = ∑ k ∈ Finset.Icc 1 K, 2 * (k * (h + 1)) := hsum_lb
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (S_of (k * (h + 1))).card * h := hsum_le
    _ = (∑ k ∈ Finset.Icc 1 K, (S_of (k * (h + 1))).card) * h := (Finset.sum_mul ..).symm
    _ ≤ steps.length * h := Nat.mul_le_mul_right h hsum_card
    _ ≤ (α0 ++ β0).length * h := Nat.mul_le_mul_right h hsteps_len
    _ = h * (α0 ++ β0).length := Nat.mul_comm _ _

end ClosedLoopBound

section TriangleCutting

variable {G S : Type*} [Group G] (gen : S → G)

private lemma toFinset_nonempty_of_ne_nil {α : Type*} (l : List α) (hne : l ≠ []) :
    l.toFinset.Nonempty :=
  ⟨l.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩

private def setDist (q : G) (vs : List G) (hne : vs ≠ []) : ℕ :=
  vs.toFinset.inf' (toFinset_nonempty_of_ne_nil vs hne) (fun v => wordDist gen q v)

private lemma setDist_le {q v : G} {vs : List G} (hne : vs ≠ []) (hv : v ∈ vs) :
    setDist gen q vs hne ≤ wordDist gen q v :=
  Finset.inf'_le _ (List.mem_toFinset.mpr hv)

private lemma exists_mem_setDist (q : G) (vs : List G) (hne : vs ≠ []) :
    ∃ v ∈ vs, wordDist gen q v = setDist gen q vs hne := by
  rcases Finset.exists_mem_eq_inf' (toFinset_nonempty_of_ne_nil vs hne)
      (fun v => wordDist gen q v) with ⟨v, hv, heq⟩
  exact ⟨v, List.mem_toFinset.mp hv, heq.symm⟩

private lemma walkVertices_ne_nil (x : G) (w : Word S) : walkVertices gen x w ≠ [] :=
  List.ne_nil_of_length_pos (by rw [walkVertices_length]; omega)

private lemma triangle_cut_loop (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {a b c p : G} {α β γ : Word S} {D : ℕ} (hDpos : 0 < D)
    (hα : IsGeodesic gen b c α) (hβ : IsGeodesic gen c a β) (hγ : IsGeodesic gen a b γ)
    (hp_mem : p ∈ walkVertices gen b α)
    (hp_dist : ∀ q, (q ∈ walkVertices gen c β ∨ q ∈ walkVertices gen a γ) → D ≤ wordDist gen p q)
    (hα_ub : ∀ q ∈ walkVertices gen b α,
      ∃ r, (r ∈ walkVertices gen c β ∨ r ∈ walkVertices gen a γ) ∧ wordDist gen q r ≤ D)
    (hγ_ub : ∀ q ∈ walkVertices gen a γ,
      ∃ r, (r ∈ walkVertices gen b α ∨ r ∈ walkVertices gen c β) ∧ wordDist gen q r ≤ D)
    (hβ_ub : ∀ q ∈ walkVertices gen c β,
      ∃ r, (r ∈ walkVertices gen b α ∨ r ∈ walkVertices gen a γ) ∧ wordDist gen q r ≤ D) :
    ∃ (g0 g1 : G) (α0 β0 : Word S) (t_p : ℕ),
      IsGeodesic gen g0 g1 α0 ∧
      evalWord gen (α0 ++ β0) = 1 ∧
      t_p ≤ α0.length ∧
      p = g0 * evalWord gen (α0.take t_p) ∧
      (∀ v ∈ walkVertices gen g1 β0, D ≤ wordDist gen p v) ∧
      (α0 ++ β0).length ≤ 28 * D := by
  rcases (mem_walkVertices_iff gen b α p).mp hp_mem with ⟨t_p, htp, rfl⟩
  set p' := b * evalWord gen (α.take t_p)
  -- Helper: geodesic along a side between any two vertices on that side
  have side_path : ∀ {x y : G} {w : Word S} (_ : IsGeodesic gen x y w) {v₁ v₂ : G}
      (_ : v₁ ∈ walkVertices gen x w) (_ : v₂ ∈ walkVertices gen x w),
      ∃ σ : Word S, v₁ * evalWord gen σ = v₂ ∧ σ.length = wordDist gen v₁ v₂ ∧
        ∀ z ∈ walkVertices gen v₁ σ, z ∈ walkVertices gen x w := by
    intro x y w hw v₁ v₂ hv₁ hv₂
    rcases (mem_walkVertices_iff gen x w v₁).mp hv₁ with ⟨i, hi, rfl⟩
    rcases (mem_walkVertices_iff gen x w v₂).mp hv₂ with ⟨j, hj, rfl⟩
    by_cases hij : i ≤ j
    · refine ⟨(w.drop i).take (j - i), (geodesic_subsegment gen hw hij hj).1,
        (geodesic_subsegment gen hw hij hj).2, ?_⟩
      intro z hz
      exact mem_walkVertices_subword gen x w hij hj hz
    · have hji : j ≤ i := by omega
      have hsub := geodesic_subsegment gen hw hji hi
      refine ⟨invWord ((w.drop j).take (i - j)), ?_, ?_, ?_⟩
      · rw [evalWord_invWord, ← hsub.1, mul_inv_cancel_right]
      · rw [invWord_length, hsub.2, wordDist_symm gen hgen]
      · intro z hz
        rw [← hsub.1, mem_walkVertices_invWord] at hz
        exact mem_walkVertices_subword gen x w hji hi hz
  -- Helper: build a short loop given endpoints s1 ≤ t_p ≤ s2 on α and a path ρ from v2 to v1
  have mk_loop : ∀ (s1 s2 : ℕ), s1 ≤ t_p → t_p ≤ s2 → s2 ≤ α.length →
      ∀ (ρ : Word S),
      b * evalWord gen (α.take s2) * evalWord gen ρ = b * evalWord gen (α.take s1) →
      (∀ v ∈ walkVertices gen (b * evalWord gen (α.take s2)) ρ, D ≤ wordDist gen p' v) →
      (s2 - s1) + ρ.length ≤ 28 * D →
      ∃ (g0 g1 : G) (α0 β0 : Word S) (tp0 : ℕ),
        IsGeodesic gen g0 g1 α0 ∧ evalWord gen (α0 ++ β0) = 1 ∧
        tp0 ≤ α0.length ∧ p' = g0 * evalWord gen (α0.take tp0) ∧
        (∀ v ∈ walkVertices gen g1 β0, D ≤ wordDist gen p' v) ∧
        (α0 ++ β0).length ≤ 28 * D := by
    intro s1 s2 hs1 hs2 hs2l ρ hρ_eq hρ_dist hρ_len
    set g0 := b * evalWord gen (α.take s1)
    set g1 := b * evalWord gen (α.take s2)
    set α0 := (α.drop s1).take (s2 - s1)
    have hα0_geo : IsGeodesic gen g0 g1 α0 := geodesic_subsegment gen hα (by omega) hs2l
    have hα0_len : α0.length = s2 - s1 := by
      simp [α0, List.length_take, List.length_drop]; omega
    have hloop : evalWord gen (α0 ++ ρ) = 1 := by
      have h1 : g0 * evalWord gen (α0 ++ ρ) = g0 := by
        rw [evalWord_append, ← mul_assoc, hα0_geo.1, hρ_eq]
      exact mul_left_cancel (a := g0) (by simpa using h1)
    have htp_eq : p' = g0 * evalWord gen (α0.take (t_p - s1)) := by
      have htk : α.take s1 ++ α0.take (t_p - s1) = α.take t_p := by
        simp only [α0, List.take_take, Nat.min_eq_left (by omega : t_p - s1 ≤ s2 - s1)]
        have := (List.take_append_drop s1 (α.take t_p)).symm
        rw [this, List.take_take, Nat.min_eq_left hs1, List.drop_take]
      simp only [p', g0, mul_assoc, ← evalWord_append, htk]
    refine ⟨g0, g1, α0, ρ, t_p - s1, hα0_geo, hloop, by omega, htp_eq, hρ_dist, ?_⟩
    rw [List.length_append, hα0_len]
    exact hρ_len
  -- Choose sL and sR at distance ≤ 2*D from t_p along α
  set sL := t_p - 2 * D
  set sR := min α.length (t_p + 2 * D)
  set x := b * evalWord gen (α.take sL)
  set y := b * evalWord gen (α.take sR)
  have hx_choice : ∃ (x' : G) (σx : Word S),
      (x' ∈ walkVertices gen c β ∨ x' ∈ walkVertices gen a γ) ∧
      IsGeodesic gen x x' σx ∧ σx.length ≤ D ∧
      (∀ w ∈ walkVertices gen x σx, D ≤ wordDist gen p' w) := by
    by_cases h0 : sL = 0
    · have hxb : x = b := by simp [x, h0, evalWord_nil]
      refine ⟨b, [], Or.inr (by rw [← hγ.1]; exact end_mem_walkVertices gen a γ),
        ⟨by simp [hxb, evalWord_nil], by simp [hxb, wordDist_self]⟩, Nat.zero_le D, ?_⟩
      intro w hw
      simp only [walkVertices, List.mem_singleton] at hw
      subst hw
      rw [hxb]
      exact hp_dist b (Or.inr (by rw [← hγ.1]; exact end_mem_walkVertices gen a γ))
    · have hdx : wordDist gen p' x = 2 * D := by
        rw [wordDist_symm gen hgen]
        have := geodesic_dist_take gen hα (i := sL) (j := t_p) (by omega) htp
        simpa [p', x, show t_p - sL = 2 * D by omega] using this
      have hx_mem : x ∈ walkVertices gen b α :=
        (mem_walkVertices_iff gen b α x).mpr ⟨sL, by omega, rfl⟩
      rcases hα_ub x hx_mem with ⟨x', hx'_side, hxx'⟩
      rcases exists_geodesic gen hgen x x' with ⟨σx, hσx⟩
      refine ⟨x', σx, hx'_side, hσx, by rw [hσx.2]; exact hxx', ?_⟩
      intro w hw
      rcases (mem_walkVertices_iff gen x σx w).mp hw with ⟨k, hk, rfl⟩
      have hxw : wordDist gen x (x * evalWord gen (σx.take k)) ≤ D := by
        have := geodesic_dist_take gen hσx (i := 0) (j := k) (Nat.zero_le _) hk
        simp only [List.take_zero, evalWord_nil, mul_one, Nat.sub_zero] at this
        rw [hσx.2] at hk
        omega
      have htri := wordDist_triangle gen hgen p' (x * evalWord gen (σx.take k)) x
      rw [wordDist_symm gen hgen (x * evalWord gen (σx.take k)) x] at htri
      omega
  have hy_choice : ∃ (y' : G) (σy : Word S),
      (y' ∈ walkVertices gen c β ∨ y' ∈ walkVertices gen a γ) ∧
      IsGeodesic gen y y' σy ∧ σy.length ≤ D ∧
      (∀ w ∈ walkVertices gen y σy, D ≤ wordDist gen p' w) := by
    by_cases h0 : sR = α.length
    · have hyc : y = c := by simp [y, h0, hα.1]
      refine ⟨c, [], Or.inl (start_mem_walkVertices gen c β),
        ⟨by simp [hyc, evalWord_nil], by simp [hyc, wordDist_self]⟩, Nat.zero_le D, ?_⟩
      intro w hw
      simp only [walkVertices, List.mem_singleton] at hw
      subst hw
      rw [hyc]
      exact hp_dist c (Or.inl (start_mem_walkVertices gen c β))
    · have hdy : wordDist gen p' y = 2 * D := by
        have := geodesic_dist_take gen hα (i := t_p) (j := sR) (by omega) (by omega)
        simpa [p', y, show sR - t_p = 2 * D by omega] using this
      have hy_mem : y ∈ walkVertices gen b α :=
        (mem_walkVertices_iff gen b α y).mpr ⟨sR, by omega, rfl⟩
      rcases hα_ub y hy_mem with ⟨y', hy'_side, hyy'⟩
      rcases exists_geodesic gen hgen y y' with ⟨σy, hσy⟩
      refine ⟨y', σy, hy'_side, hσy, by rw [hσy.2]; exact hyy', ?_⟩
      intro w hw
      rcases (mem_walkVertices_iff gen y σy w).mp hw with ⟨k, hk, rfl⟩
      have hyw : wordDist gen y (y * evalWord gen (σy.take k)) ≤ D := by
        have := geodesic_dist_take gen hσy (i := 0) (j := k) (Nat.zero_le _) hk
        simp only [List.take_zero, evalWord_nil, mul_one, Nat.sub_zero] at this
        rw [hσy.2] at hk
        omega
      have htri := wordDist_triangle gen hgen p' (y * evalWord gen (σy.take k)) y
      rw [wordDist_symm gen hgen (y * evalWord gen (σy.take k)) y] at htri
      omega
  rcases hx_choice with ⟨x', σx, hx'_side, hσx, hσx_len, hσx_dist⟩
  rcases hy_choice with ⟨y', σy, hy'_side, hσy, hσy_len, hσy_dist⟩
  have hxx'_dist : wordDist gen x x' ≤ D := hσx.2 ▸ hσx_len
  have hyy'_dist : wordDist gen y y' ≤ D := hσy.2 ▸ hσy_len
  have hxy_dist : wordDist gen x y = sR - sL :=
    geodesic_dist_take gen hα (by omega) (by omega)
  have hpx_le : wordDist gen p' x ≤ 2 * D := by
    rw [wordDist_symm gen hgen]
    have h1 := geodesic_dist_take gen hα (i := sL) (j := t_p) (by omega) htp
    change wordDist gen x p' = t_p - sL at h1
    omega
  have hpy_le : wordDist gen p' y ≤ 2 * D := by
    have h1 := geodesic_dist_take gen hα (i := t_p) (j := sR) (by omega) (by omega)
    change wordDist gen p' y = sR - t_p at h1
    omega
  have hx'y'_le : wordDist gen x' y' ≤ 6 * D := by
    have h1 := wordDist_triangle gen hgen x' x y'
    have h2 := wordDist_triangle gen hgen x y y'
    rw [wordDist_symm gen hgen x' x] at h1
    omega
  -- Helper for Case 1: x' and y' on the same side (both on β or both on γ)
  have same_side_β : x' ∈ walkVertices gen c β → y' ∈ walkVertices gen c β →
      ∃ (g0 g1 : G) (α0 β0 : Word S) (tp0 : ℕ),
        IsGeodesic gen g0 g1 α0 ∧ evalWord gen (α0 ++ β0) = 1 ∧
        tp0 ≤ α0.length ∧ p' = g0 * evalWord gen (α0.take tp0) ∧
        (∀ v ∈ walkVertices gen g1 β0, D ≤ wordDist gen p' v) ∧
        (α0 ++ β0).length ≤ 28 * D := by
    intro hxβ hyβ
    rcases side_path hβ hyβ hxβ with ⟨τ, hτ_eq, hτ_len, hτ_mem⟩
    refine mk_loop sL sR (by omega) (by omega) (by omega) (σy ++ τ ++ invWord σx) ?_ ?_ ?_
    · change y * evalWord gen (σy ++ τ ++ invWord σx) = x
      simp only [evalWord_append, evalWord_invWord, ← mul_assoc, hσy.1, hτ_eq, ← hσx.1,
        mul_inv_cancel_right]
    · intro v hv
      change v ∈ walkVertices gen y (σy ++ τ ++ invWord σx) at hv
      rw [mem_walkVertices_append, mem_walkVertices_append] at hv
      rcases hv with (h1 | h2) | h3
      · exact hσy_dist v h1
      · rw [hσy.1] at h2; exact hp_dist v (Or.inl (hτ_mem v h2))
      · rw [evalWord_append, ← mul_assoc, hσy.1, hτ_eq, ← hσx.1, mem_walkVertices_invWord] at h3
        exact hσx_dist v h3
    · simp only [List.length_append, invWord_length, hτ_len]
      rw [wordDist_symm gen hgen y' x']
      omega
  have same_side_γ : x' ∈ walkVertices gen a γ → y' ∈ walkVertices gen a γ →
      ∃ (g0 g1 : G) (α0 β0 : Word S) (tp0 : ℕ),
        IsGeodesic gen g0 g1 α0 ∧ evalWord gen (α0 ++ β0) = 1 ∧
        tp0 ≤ α0.length ∧ p' = g0 * evalWord gen (α0.take tp0) ∧
        (∀ v ∈ walkVertices gen g1 β0, D ≤ wordDist gen p' v) ∧
        (α0 ++ β0).length ≤ 28 * D := by
    intro hxγ hyγ
    rcases side_path hγ hyγ hxγ with ⟨τ, hτ_eq, hτ_len, hτ_mem⟩
    refine mk_loop sL sR (by omega) (by omega) (by omega) (σy ++ τ ++ invWord σx) ?_ ?_ ?_
    · change y * evalWord gen (σy ++ τ ++ invWord σx) = x
      simp only [evalWord_append, evalWord_invWord, ← mul_assoc, hσy.1, hτ_eq, ← hσx.1,
        mul_inv_cancel_right]
    · intro v hv
      change v ∈ walkVertices gen y (σy ++ τ ++ invWord σx) at hv
      rw [mem_walkVertices_append, mem_walkVertices_append] at hv
      rcases hv with (h1 | h2) | h3
      · exact hσy_dist v h1
      · rw [hσy.1] at h2; exact hp_dist v (Or.inr (hτ_mem v h2))
      · rw [evalWord_append, ← mul_assoc, hσy.1, hτ_eq, ← hσx.1, mem_walkVertices_invWord] at h3
        exact hσx_dist v h3
    · simp only [List.length_append, invWord_length, hτ_len]
      rw [wordDist_symm gen hgen y' x']
      omega
  -- Helper for Subcase 2A: d(x', a) ≤ 7*D (handles both (x'∈γ, y'∈β) and (x'∈β, y'∈γ)!)
  have via_apex : ∀ (hx_in : x' ∈ walkVertices gen c β ∨ x' ∈ walkVertices gen a γ)
      (hy_in : y' ∈ walkVertices gen c β ∨ y' ∈ walkVertices gen a γ),
      wordDist gen x' a ≤ 7 * D →
      ∃ (g0 g1 : G) (α0 β0 : Word S) (tp0 : ℕ),
        IsGeodesic gen g0 g1 α0 ∧ evalWord gen (α0 ++ β0) = 1 ∧
        tp0 ≤ α0.length ∧ p' = g0 * evalWord gen (α0.take tp0) ∧
        (∀ v ∈ walkVertices gen g1 β0, D ≤ wordDist gen p' v) ∧
        (α0 ++ β0).length ≤ 28 * D := by
    intro hx_in hy_in hxa
    have haβ : a ∈ walkVertices gen c β := by rw [← hβ.1]; exact end_mem_walkVertices gen c β
    have haγ : a ∈ walkVertices gen a γ := start_mem_walkVertices gen a γ
    have hpath_y : ∃ τ1 : Word S, y' * evalWord gen τ1 = a ∧ τ1.length = wordDist gen y' a ∧
        ∀ v ∈ walkVertices gen y' τ1, v ∈ walkVertices gen c β ∨ v ∈ walkVertices gen a γ := by
      rcases hy_in with hyβ | hyγ
      · rcases side_path hβ hyβ haβ with ⟨τ1, h1, h2, h3⟩
        exact ⟨τ1, h1, h2, fun v hv => Or.inl (h3 v hv)⟩
      · rcases side_path hγ hyγ haγ with ⟨τ1, h1, h2, h3⟩
        exact ⟨τ1, h1, h2, fun v hv => Or.inr (h3 v hv)⟩
    have hpath_x : ∃ τ2 : Word S, a * evalWord gen τ2 = x' ∧ τ2.length = wordDist gen a x' ∧
        ∀ v ∈ walkVertices gen a τ2, v ∈ walkVertices gen c β ∨ v ∈ walkVertices gen a γ := by
      rcases hx_in with hxβ | hxγ
      · rcases side_path hβ haβ hxβ with ⟨τ2, h1, h2, h3⟩
        exact ⟨τ2, h1, h2, fun v hv => Or.inl (h3 v hv)⟩
      · rcases side_path hγ haγ hxγ with ⟨τ2, h1, h2, h3⟩
        exact ⟨τ2, h1, h2, fun v hv => Or.inr (h3 v hv)⟩
    rcases hpath_y with ⟨τ1, hτ1_eq, hτ1_len, hτ1_mem⟩
    rcases hpath_x with ⟨τ2, hτ2_eq, hτ2_len, hτ2_mem⟩
    have hya : wordDist gen y' a ≤ 13 * D := by
      have := wordDist_triangle gen hgen y' x' a
      rw [wordDist_symm gen hgen y' x'] at this
      omega
    refine mk_loop sL sR (by omega) (by omega) (by omega) (σy ++ τ1 ++ τ2 ++ invWord σx) ?_ ?_ ?_
    · change y * evalWord gen (σy ++ τ1 ++ τ2 ++ invWord σx) = x
      simp only [evalWord_append, evalWord_invWord, ← mul_assoc, hσy.1, hτ1_eq, hτ2_eq, ← hσx.1,
        mul_inv_cancel_right]
    · intro v hv
      change v ∈ walkVertices gen y (σy ++ τ1 ++ τ2 ++ invWord σx) at hv
      rw [mem_walkVertices_append, mem_walkVertices_append, mem_walkVertices_append] at hv
      rcases hv with ((h1 | h2) | h3) | h4
      · exact hσy_dist v h1
      · rw [hσy.1] at h2; exact hp_dist v (hτ1_mem v h2)
      · rw [evalWord_append, ← mul_assoc, hσy.1, hτ1_eq] at h3; exact hp_dist v (hτ2_mem v h3)
      · rw [evalWord_append, evalWord_append, ← mul_assoc, ← mul_assoc, hσy.1, hτ1_eq, hτ2_eq,
          ← hσx.1, mem_walkVertices_invWord] at h4
        exact hσx_dist v h4
    · simp only [List.length_append, invWord_length, hτ1_len, hτ2_len]
      rw [wordDist_symm gen hgen a x']
      omega
  -- Split into the 4 combinations of (x'_side, y'_side)
  rcases hx'_side with hxβ | hxγ
  · rcases hy'_side with hyβ | hyγ
    · exact same_side_β hxβ hyβ
    · -- x' ∈ β, y' ∈ γ: walk along β from x' toward c = β(0) at distance 7D.
      rcases (mem_walkVertices_iff gen c β x').mp hxβ with ⟨ix, hix, hx'eq⟩
      by_cases hcx' : ix ≤ 7 * D
      · -- d(c, x') = ix ≤ 7D, so α_{[x, c]} ++ β_{[c, x']} ++ σx⁻¹ closes the loop!
        have hcx_le : α.length - sL ≤ 8 * D := by
          have h1 := geodesic_dist_take gen hα (i := sL) (j := α.length) (by omega) le_rfl
          have h2 := geodesic_dist_take gen hβ (i := 0) (j := ix) (Nat.zero_le _) hix
          simp only [List.take_zero, evalWord_nil, mul_one, Nat.sub_zero, ← hx'eq] at h2
          simp only [List.take_length, hα.1] at h1
          change wordDist gen x c = α.length - sL at h1
          have htri := wordDist_triangle gen hgen x x' c
          rw [wordDist_symm gen hgen x' c] at htri
          omega
        rcases side_path hβ (start_mem_walkVertices gen c β) hxβ with ⟨τ, hτ_eq, hτ_len, hτ_mem⟩
        have hc_eq : b * evalWord gen (α.take α.length) = c := by simp [hα.1]
        refine mk_loop sL α.length (by omega) htp le_rfl (τ ++ invWord σx) ?_ ?_ ?_
        · change b * evalWord gen (α.take α.length) * evalWord gen (τ ++ invWord σx) = x
          simp only [hc_eq, evalWord_append, evalWord_invWord, ← mul_assoc, hτ_eq, ← hσx.1,
            mul_inv_cancel_right]
        · intro v hv
          rw [hc_eq, mem_walkVertices_append] at hv
          rcases hv with h1 | h2
          · exact hp_dist v (Or.inl (hτ_mem v h1))
          · rw [hτ_eq, ← hσx.1, mem_walkVertices_invWord] at h2
            exact hσx_dist v h2
        · have hdcx' : wordDist gen c x' = ix := by
            have := geodesic_dist_take gen hβ (i := 0) (j := ix) (Nat.zero_le _) hix
            simpa [evalWord_nil, ← hx'eq] using this
          simp only [List.length_append, invWord_length, hτ_len, hdcx']
          omega
      · -- ix > 7D: pick u = β(ix - 7D) on β toward c!
        push Not at hcx'
        set u := c * evalWord gen (β.take (ix - 7 * D))
        have hu_mem : u ∈ walkVertices gen c β :=
          (mem_walkVertices_iff gen c β u).mpr ⟨ix - 7 * D, by omega, rfl⟩
        have hdx'u : wordDist gen x' u = 7 * D := by
          rw [wordDist_symm gen hgen, hx'eq]
          have := geodesic_dist_take gen hβ (i := ix - 7 * D) (j := ix) (by omega) hix
          simpa [u, show ix - (ix - 7 * D) = 7 * D by omega] using this
        have hdu_p : 4 * D ≤ wordDist gen p' u := by
          have h1 := wordDist_triangle gen hgen p' x x'
          have h2 := wordDist_triangle gen hgen x' p' u
          rw [wordDist_symm gen hgen x' p'] at h2
          omega
        rcases hβ_ub u hu_mem with ⟨z, hz_side, huz⟩
        rcases exists_geodesic gen hgen u z with ⟨σu, hσu⟩
        have hσu_dist : ∀ w ∈ walkVertices gen u σu, D ≤ wordDist gen p' w := by
          intro w hw
          rcases (mem_walkVertices_iff gen u σu w).mp hw with ⟨k, hk, rfl⟩
          have huw : wordDist gen u (u * evalWord gen (σu.take k)) ≤ D := by
            have := geodesic_dist_take gen hσu (i := 0) (j := k) (Nat.zero_le _) hk
            simp only [List.take_zero, evalWord_nil, mul_one, Nat.sub_zero] at this
            rw [hσu.2] at hk
            omega
          have htri := wordDist_triangle gen hgen p' (u * evalWord gen (σu.take k)) u
          rw [wordDist_symm gen hgen (u * evalWord gen (σu.take k)) u] at htri
          omega
        rcases hz_side with hzα | hzγ
        · -- z ∈ α: prove sR < sz (so α_{[x, z]} brackets p'!)
          rcases (mem_walkVertices_iff gen b α z).mp hzα with ⟨sz, hsz, hz_eq⟩
          have hdz_p : 3 * D ≤ wordDist gen p' z := by
            have htri := wordDist_triangle gen hgen p' z u
            rw [wordDist_symm gen hgen z u] at htri
            omega
          have hsz_gt : sR < sz := by
            by_contra hle
            push Not at hle
            by_cases hsL_le : sL ≤ sz
            · have hdpz := geodesic_dist_abs gen hgen hα htp hsz
              simp only [← hz_eq] at hdpz
              change wordDist gen p' z = _ at hdpz
              split_ifs at hdpz <;> omega
            · -- sz < sL gives d(c, z) > d(c, x), contradicting d(c, z) ≤ d(c, u) + D = ix - 6D!
              have hdcu : wordDist gen c u = ix - 7 * D := by
                have := geodesic_dist_take gen hβ (i := 0) (j := ix - 7 * D) (Nat.zero_le _)
                  (by omega)
                simpa [evalWord_nil, u] using this
              have hdcx' : wordDist gen c x' = ix := by
                have := geodesic_dist_take gen hβ (i := 0) (j := ix) (Nat.zero_le _) hix
                simpa [evalWord_nil, ← hx'eq] using this
              have hdcz : wordDist gen c z = α.length - sz := by
                rw [wordDist_symm gen hgen]
                have := geodesic_dist_take gen hα (i := sz) (j := α.length) hsz le_rfl
                simpa [hα.1, ← hz_eq] using this
              have hdcx : wordDist gen c x = α.length - sL := by
                rw [wordDist_symm gen hgen]
                have := geodesic_dist_take gen hα (i := sL) (j := α.length) (by omega) le_rfl
                simpa [hα.1, x] using this
              have ht1 := wordDist_triangle gen hgen c u z
              have ht2 := wordDist_triangle gen hgen c x x'
              omega
          rcases side_path hβ hu_mem hxβ with ⟨τ, hτ_eq, hτ_len, hτ_mem⟩
          have hxz_le : sz - sL ≤ 9 * D := by
            have hd := geodesic_dist_take gen hα (i := sL) (j := sz) (by omega) hsz
            rw [← hz_eq] at hd
            change wordDist gen x z = sz - sL at hd
            have ht1 := wordDist_triangle gen hgen x x' z
            have ht2 := wordDist_triangle gen hgen x' u z
            omega
          refine mk_loop sL sz (by omega) (by omega) hsz (invWord σu ++ τ ++ invWord σx) ?_ ?_ ?_
          · change b * evalWord gen (α.take sz) * evalWord gen (invWord σu ++ τ ++ invWord σx) = x
            simp only [← hz_eq, evalWord_append, evalWord_invWord, ← mul_assoc, ← hσu.1,
              mul_inv_cancel_right, hτ_eq, ← hσx.1]
          · intro v hv
            rw [← hz_eq, mem_walkVertices_append, mem_walkVertices_append] at hv
            rcases hv with (h1 | h2) | h3
            · rw [← hσu.1, mem_walkVertices_invWord] at h1
              exact hσu_dist v h1
            · rw [← hσu.1, evalWord_invWord, mul_inv_cancel_right] at h2
              exact hp_dist v (Or.inl (hτ_mem v h2))
            · rw [evalWord_append, ← mul_assoc, ← hσu.1, evalWord_invWord, mul_inv_cancel_right,
                hτ_eq, ← hσx.1, mem_walkVertices_invWord] at h3
              exact hσx_dist v h3
          · simp only [List.length_append, invWord_length, hτ_len, wordDist_symm gen hgen u x',
              hdx'u, hσu.2]
            omega
        · -- z ∈ γ (same side as y'!)
          rcases side_path hγ hyγ hzγ with ⟨τ1, hτ1_eq, hτ1_len, hτ1_mem⟩
          rcases side_path hβ hu_mem hxβ with ⟨τ2, hτ2_eq, hτ2_len, hτ2_mem⟩
          have hy'z : wordDist gen y' z ≤ 14 * D := by
            have ht1 := wordDist_triangle gen hgen y' x' z
            have ht2 := wordDist_triangle gen hgen x' u z
            rw [wordDist_symm gen hgen y' x'] at ht1
            omega
          refine mk_loop sL sR (by omega) (by omega) (by omega)
            (σy ++ τ1 ++ invWord σu ++ τ2 ++ invWord σx) ?_ ?_ ?_
          · change y * evalWord gen (σy ++ τ1 ++ invWord σu ++ τ2 ++ invWord σx) = x
            simp only [evalWord_append, evalWord_invWord, ← mul_assoc, hσy.1, hτ1_eq, ← hσu.1,
              mul_inv_cancel_right, hτ2_eq, ← hσx.1]
          · intro v hv
            change v ∈ walkVertices gen y (σy ++ τ1 ++ invWord σu ++ τ2 ++ invWord σx) at hv
            rw [mem_walkVertices_append, mem_walkVertices_append, mem_walkVertices_append,
              mem_walkVertices_append] at hv
            rcases hv with (((h1 | h2) | h3) | h4) | h5
            · exact hσy_dist v h1
            · rw [hσy.1] at h2; exact hp_dist v (Or.inr (hτ1_mem v h2))
            · rw [evalWord_append, ← mul_assoc, hσy.1, hτ1_eq, ← hσu.1,
                mem_walkVertices_invWord] at h3
              exact hσu_dist v h3
            · rw [evalWord_append, evalWord_append, ← mul_assoc, ← mul_assoc, hσy.1, hτ1_eq,
                ← hσu.1, evalWord_invWord, mul_inv_cancel_right] at h4
              exact hp_dist v (Or.inl (hτ2_mem v h4))
            · rw [evalWord_append, evalWord_append, evalWord_append, ← mul_assoc, ← mul_assoc,
                ← mul_assoc, hσy.1, hτ1_eq, ← hσu.1, evalWord_invWord, mul_inv_cancel_right,
                hτ2_eq, ← hσx.1, mem_walkVertices_invWord] at h5
              exact hσx_dist v h5
          · simp only [List.length_append, invWord_length, hτ1_len, hτ2_len,
              wordDist_symm gen hgen u x', hdx'u, hσu.2]
            omega
  · rcases hy'_side with hyβ | hyγ
    · -- x' ∈ γ, y' ∈ β
      by_cases hxa : wordDist gen x' a ≤ 7 * D
      · exact via_apex (Or.inr hxγ) (Or.inl hyβ) hxa
      · push Not at hxa
        rcases (mem_walkVertices_iff gen a γ x').mp hxγ with ⟨ix, hix, hx'eq⟩
        have hix_ge : 7 * D ≤ ix := by
          have := geodesic_dist_take gen hγ (i := 0) (j := ix) (Nat.zero_le _) hix
          simp only [List.take_zero, evalWord_nil, mul_one, Nat.sub_zero, ← hx'eq] at this
          rw [wordDist_symm gen hgen] at this
          omega
        set u := a * evalWord gen (γ.take (ix - 7 * D))
        have hu_mem : u ∈ walkVertices gen a γ :=
          (mem_walkVertices_iff gen a γ u).mpr ⟨ix - 7 * D, by omega, rfl⟩
        have hdx'u : wordDist gen x' u = 7 * D := by
          rw [wordDist_symm gen hgen, hx'eq]
          have := geodesic_dist_take gen hγ (i := ix - 7 * D) (j := ix) (by omega) hix
          simpa [u, show ix - (ix - 7 * D) = 7 * D by omega] using this
        have hdu_p : 4 * D ≤ wordDist gen p' u := by
          have h1 := wordDist_triangle gen hgen p' x x'
          have h2 := wordDist_triangle gen hgen x' p' u
          rw [wordDist_symm gen hgen x' p'] at h2
          omega
        rcases hγ_ub u hu_mem with ⟨z, hz_side, huz⟩
        rcases exists_geodesic gen hgen u z with ⟨σu, hσu⟩
        have hσu_dist : ∀ w ∈ walkVertices gen u σu, D ≤ wordDist gen p' w := by
          intro w hw
          rcases (mem_walkVertices_iff gen u σu w).mp hw with ⟨k, hk, rfl⟩
          have huw : wordDist gen u (u * evalWord gen (σu.take k)) ≤ D := by
            have := geodesic_dist_take gen hσu (i := 0) (j := k) (Nat.zero_le _) hk
            simp only [List.take_zero, evalWord_nil, mul_one, Nat.sub_zero] at this
            rw [hσu.2] at hk
            omega
          have htri := wordDist_triangle gen hgen p' (u * evalWord gen (σu.take k)) u
          rw [wordDist_symm gen hgen (u * evalWord gen (σu.take k)) u] at htri
          omega
        rcases hz_side with hzα | hzβ
        · -- z ∈ α: prove sR < sz
          rcases (mem_walkVertices_iff gen b α z).mp hzα with ⟨sz, hsz, hz_eq⟩
          have hdz_p : 3 * D ≤ wordDist gen p' z := by
            have htri := wordDist_triangle gen hgen p' z u
            rw [wordDist_symm gen hgen z u] at htri
            omega
          have hsz_gt : sR < sz := by
            by_contra hle
            push Not at hle
            by_cases hsL_le : sL ≤ sz
            · have hdpz := geodesic_dist_abs gen hgen hα htp hsz
              simp only [← hz_eq] at hdpz
              change wordDist gen p' z = _ at hdpz
              split_ifs at hdpz <;> omega
            · -- sz < sL: contradicts d(b, u) = d(b, x') + 7D!
              have hdbu : wordDist gen b u = γ.length - (ix - 7 * D) := by
                rw [wordDist_symm gen hgen]
                have := geodesic_dist_take gen hγ (i := ix - 7 * D) (j := γ.length)
                  (by omega) le_rfl
                simpa [u, hγ.1] using this
              have hdbx' : wordDist gen b x' = γ.length - ix := by
                rw [wordDist_symm gen hgen, hx'eq]
                have := geodesic_dist_take gen hγ (i := ix) (j := γ.length) hix le_rfl
                simpa [hγ.1] using this
              have hdbz : wordDist gen b z = sz := by
                have := geodesic_dist_take gen hα (i := 0) (j := sz) (Nat.zero_le _) hsz
                simpa [evalWord_nil, ← hz_eq] using this
              have hdbx : wordDist gen b x = sL := by
                have := geodesic_dist_take gen hα (i := 0) (j := sL) (Nat.zero_le _) (by omega)
                simpa [evalWord_nil, x] using this
              have ht1 := wordDist_triangle gen hgen b z u
              have ht2 := wordDist_triangle gen hgen b x' x
              rw [wordDist_symm gen hgen z u] at ht1
              rw [wordDist_symm gen hgen x' x] at ht2
              omega
          rcases side_path hγ hu_mem hxγ with ⟨τ, hτ_eq, hτ_len, hτ_mem⟩
          have hxz_le : sz - sL ≤ 9 * D := by
            have hd := geodesic_dist_take gen hα (i := sL) (j := sz) (by omega) hsz
            rw [← hz_eq] at hd
            change wordDist gen x z = sz - sL at hd
            have ht1 := wordDist_triangle gen hgen x x' z
            have ht2 := wordDist_triangle gen hgen x' u z
            omega
          refine mk_loop sL sz (by omega) (by omega) hsz (invWord σu ++ τ ++ invWord σx) ?_ ?_ ?_
          · change b * evalWord gen (α.take sz) * evalWord gen (invWord σu ++ τ ++ invWord σx) = x
            simp only [← hz_eq, evalWord_append, evalWord_invWord, ← mul_assoc, ← hσu.1,
              mul_inv_cancel_right, hτ_eq, ← hσx.1]
          · intro v hv
            rw [← hz_eq, mem_walkVertices_append, mem_walkVertices_append] at hv
            rcases hv with (h1 | h2) | h3
            · rw [← hσu.1, mem_walkVertices_invWord] at h1
              exact hσu_dist v h1
            · rw [← hσu.1, evalWord_invWord, mul_inv_cancel_right] at h2
              exact hp_dist v (Or.inr (hτ_mem v h2))
            · rw [evalWord_append, ← mul_assoc, ← hσu.1, evalWord_invWord, mul_inv_cancel_right,
                hτ_eq, ← hσx.1, mem_walkVertices_invWord] at h3
              exact hσx_dist v h3
          · simp only [List.length_append, invWord_length, hτ_len, wordDist_symm gen hgen u x',
              hdx'u, hσu.2]
            omega
        · -- z ∈ β
          rcases side_path hβ hyβ hzβ with ⟨τ1, hτ1_eq, hτ1_len, hτ1_mem⟩
          rcases side_path hγ hu_mem hxγ with ⟨τ2, hτ2_eq, hτ2_len, hτ2_mem⟩
          have hy'z : wordDist gen y' z ≤ 14 * D := by
            have ht1 := wordDist_triangle gen hgen y' x' z
            have ht2 := wordDist_triangle gen hgen x' u z
            rw [wordDist_symm gen hgen y' x'] at ht1
            omega
          refine mk_loop sL sR (by omega) (by omega) (by omega)
            (σy ++ τ1 ++ invWord σu ++ τ2 ++ invWord σx) ?_ ?_ ?_
          · change y * evalWord gen (σy ++ τ1 ++ invWord σu ++ τ2 ++ invWord σx) = x
            simp only [evalWord_append, evalWord_invWord, ← mul_assoc, hσy.1, hτ1_eq, ← hσu.1,
              mul_inv_cancel_right, hτ2_eq, ← hσx.1]
          · intro v hv
            change v ∈ walkVertices gen y (σy ++ τ1 ++ invWord σu ++ τ2 ++ invWord σx) at hv
            rw [mem_walkVertices_append, mem_walkVertices_append, mem_walkVertices_append,
              mem_walkVertices_append] at hv
            rcases hv with (((h1 | h2) | h3) | h4) | h5
            · exact hσy_dist v h1
            · rw [hσy.1] at h2; exact hp_dist v (Or.inl (hτ1_mem v h2))
            · rw [evalWord_append, ← mul_assoc, hσy.1, hτ1_eq, ← hσu.1,
                mem_walkVertices_invWord] at h3
              exact hσu_dist v h3
            · rw [evalWord_append, evalWord_append, ← mul_assoc, ← mul_assoc, hσy.1, hτ1_eq,
                ← hσu.1, evalWord_invWord, mul_inv_cancel_right] at h4
              exact hp_dist v (Or.inr (hτ2_mem v h4))
            · rw [evalWord_append, evalWord_append, evalWord_append, ← mul_assoc, ← mul_assoc,
                ← mul_assoc, hσy.1, hτ1_eq, ← hσu.1, evalWord_invWord, mul_inv_cancel_right,
                hτ2_eq, ← hσx.1, mem_walkVertices_invWord] at h5
              exact hσx_dist v h5
          · simp only [List.length_append, invWord_length, hτ1_len, hτ2_len,
              wordDist_symm gen hgen u x', hdx'u, hσu.2]
            omega
    · exact same_side_γ hxγ hyγ

end TriangleCutting

section MainTheorem

private lemma dehn_ge_two_hyperbolic {G S : Type*} [Group G] (gen : S → G)
    (R : Finset (Word S × Word S)) (m : ℕ) (hD : IsDehnPresentation gen R m) (hm : 2 ≤ m) :
    IsDeltaHyperbolic gen (15 * (m : ℝ) ^ 2) := by
  have hgen := hD.1
  intro a b c α β γ hα hβ hγ p hp
  -- Define maximum slimness distance D across all three sides of this geodesic triangle
  set Vα := walkVertices gen b α
  set Vβ := walkVertices gen c β
  set Vγ := walkVertices gen a γ
  have hVα_ne : Vα ≠ [] := walkVertices_ne_nil gen b α
  have hVβ_ne : Vβ ≠ [] := walkVertices_ne_nil gen c β
  have hVγ_ne : Vγ ≠ [] := walkVertices_ne_nil gen a γ
  have hVβγ_ne : Vβ ++ Vγ ≠ [] := List.append_ne_nil_of_left_ne_nil hVβ_ne Vγ
  have hVγα_ne : Vγ ++ Vα ≠ [] := List.append_ne_nil_of_left_ne_nil hVγ_ne Vα
  have hVαβ_ne : Vα ++ Vβ ≠ [] := List.append_ne_nil_of_left_ne_nil hVα_ne Vβ
  set Dα := Vα.toFinset.sup' (toFinset_nonempty_of_ne_nil Vα hVα_ne)
    (fun q => setDist gen q (Vβ ++ Vγ) hVβγ_ne)
  set Dβ := Vβ.toFinset.sup' (toFinset_nonempty_of_ne_nil Vβ hVβ_ne)
    (fun q => setDist gen q (Vγ ++ Vα) hVγα_ne)
  set Dγ := Vγ.toFinset.sup' (toFinset_nonempty_of_ne_nil Vγ hVγ_ne)
    (fun q => setDist gen q (Vα ++ Vβ) hVαβ_ne)
  set D := max Dα (max Dβ Dγ)
  -- Helper: bounding D when the max is achieved on α (applied symmetrically to all 3 sides)
  have bound_when_max : ∀ {a' b' c' : G} {α' β' γ' : Word S},
      IsGeodesic gen b' c' α' → IsGeodesic gen c' a' β' → IsGeodesic gen a' b' γ' →
      ∀ (p0 : G), p0 ∈ walkVertices gen b' α' →
      (∀ q, (q ∈ walkVertices gen c' β' ∨ q ∈ walkVertices gen a' γ') → D ≤ wordDist gen p0 q) →
      (∀ q ∈ walkVertices gen b' α',
        ∃ r, (r ∈ walkVertices gen c' β' ∨ r ∈ walkVertices gen a' γ') ∧ wordDist gen q r ≤ D) →
      (∀ q ∈ walkVertices gen a' γ',
        ∃ r, (r ∈ walkVertices gen b' α' ∨ r ∈ walkVertices gen c' β') ∧ wordDist gen q r ≤ D) →
      (∀ q ∈ walkVertices gen c' β',
        ∃ r, (r ∈ walkVertices gen b' α' ∨ r ∈ walkVertices gen a' γ') ∧ wordDist gen q r ≤ D) →
      D ≤ 15 * m ^ 2 := by
    intro a' b' c' α' β' γ' hα' hβ' hγ' p0 hp0 hp0_lb h1 h2 h3
    by_cases hD0 : D = 0
    · omega
    · rcases triangle_cut_loop gen hgen (by omega : 0 < D) hα' hβ' hγ' hp0 hp0_lb h1 h2 h3 with
        ⟨g0, g1, α0, β0, tp0, hα0, hloop, htp0, hp0_eq, hβ0, hlen⟩
      have hcb := closed_loop_bound gen hD hm hα0 hloop htp0 hp0_eq hβ0
      set h := m / 2
      set K := (D - 1) / (h + 1)
      have hD_le : D ≤ (K + 1) * (h + 1) := by
        have hlt := Nat.lt_div_mul_add (a := D - 1) (b := h + 1) (by omega)
        change D - 1 < K * (h + 1) + (h + 1) at hlt
        have : (K + 1) * (h + 1) = K * (h + 1) + (h + 1) := by ring
        omega
      have hmul : (h + 1) * K * (K + 1) ≤ (h + 1) * (28 * h) * (K + 1) := by
        calc (h + 1) * K * (K + 1)
            ≤ h * (α0 ++ β0).length := hcb
          _ ≤ h * (28 * D) := Nat.mul_le_mul_left h hlen
          _ ≤ h * (28 * ((K + 1) * (h + 1))) :=
              Nat.mul_le_mul_left h (Nat.mul_le_mul_left 28 hD_le)
          _ = (h + 1) * (28 * h) * (K + 1) := by ring
      have hK_le : K ≤ 28 * h := by
        have hpos : 0 < (h + 1) * (K + 1) := Nat.mul_pos (Nat.succ_pos h) (Nat.succ_pos K)
        have hmul' : K * ((h + 1) * (K + 1)) ≤ (28 * h) * ((h + 1) * (K + 1)) := by
          linarith
        exact Nat.le_of_mul_le_mul_right hmul' hpos
      have hD_h : D ≤ (28 * h + 1) * (h + 1) :=
        le_trans hD_le (Nat.mul_le_mul_right (h + 1) (by omega))
      have h2h : 2 * h ≤ m := by omega
      nlinarith
  have hα_ub : ∀ q ∈ Vα, ∃ r, (r ∈ Vβ ∨ r ∈ Vγ) ∧ wordDist gen q r ≤ D := by
    intro q hq
    rcases exists_mem_setDist gen q (Vβ ++ Vγ) hVβγ_ne with ⟨r, hr, hdr⟩
    have hle : setDist gen q (Vβ ++ Vγ) hVβγ_ne ≤ Dα :=
      Finset.le_sup' (f := fun q => setDist gen q (Vβ ++ Vγ) hVβγ_ne) (List.mem_toFinset.mpr hq)
    exact ⟨r, List.mem_append.mp hr, by omega⟩
  have hβ_ub : ∀ q ∈ Vβ, ∃ r, (r ∈ Vγ ∨ r ∈ Vα) ∧ wordDist gen q r ≤ D := by
    intro q hq
    rcases exists_mem_setDist gen q (Vγ ++ Vα) hVγα_ne with ⟨r, hr, hdr⟩
    have hle : setDist gen q (Vγ ++ Vα) hVγα_ne ≤ Dβ :=
      Finset.le_sup' (f := fun q => setDist gen q (Vγ ++ Vα) hVγα_ne) (List.mem_toFinset.mpr hq)
    exact ⟨r, List.mem_append.mp hr, by omega⟩
  have hγ_ub : ∀ q ∈ Vγ, ∃ r, (r ∈ Vα ∨ r ∈ Vβ) ∧ wordDist gen q r ≤ D := by
    intro q hq
    rcases exists_mem_setDist gen q (Vα ++ Vβ) hVαβ_ne with ⟨r, hr, hdr⟩
    have hle : setDist gen q (Vα ++ Vβ) hVαβ_ne ≤ Dγ :=
      Finset.le_sup' (f := fun q => setDist gen q (Vα ++ Vβ) hVαβ_ne) (List.mem_toFinset.mpr hq)
    exact ⟨r, List.mem_append.mp hr, by omega⟩
  have hD_bound : D ≤ 15 * m ^ 2 := by
    by_cases h1 : D = Dα
    · rcases Finset.exists_mem_eq_sup' (toFinset_nonempty_of_ne_nil Vα hVα_ne)
          (fun q => setDist gen q (Vβ ++ Vγ) hVβγ_ne) with ⟨p0, hp0, hp0_eq⟩
      refine bound_when_max hα hβ hγ p0 (List.mem_toFinset.mp hp0) ?_ hα_ub hγ_ub
        (fun q hq => by rcases hβ_ub q hq with ⟨r, hr, hd⟩; exact ⟨r, hr.symm, hd⟩)
      intro q hq
      have := setDist_le gen (q := p0) hVβγ_ne (List.mem_append.mpr hq)
      omega
    · by_cases h2 : D = Dβ
      · rcases Finset.exists_mem_eq_sup' (toFinset_nonempty_of_ne_nil Vβ hVβ_ne)
            (fun q => setDist gen q (Vγ ++ Vα) hVγα_ne) with ⟨p0, hp0, hp0_eq⟩
        refine bound_when_max hβ hγ hα p0 (List.mem_toFinset.mp hp0) ?_ hβ_ub hα_ub
          (fun q hq => by rcases hγ_ub q hq with ⟨r, hr, hd⟩; exact ⟨r, hr.symm, hd⟩)
        intro q hq
        have := setDist_le gen (q := p0) hVγα_ne (List.mem_append.mpr hq)
        omega
      · have h3 : D = Dγ := by omega
        rcases Finset.exists_mem_eq_sup' (toFinset_nonempty_of_ne_nil Vγ hVγ_ne)
            (fun q => setDist gen q (Vα ++ Vβ) hVαβ_ne) with ⟨p0, hp0, hp0_eq⟩
        refine bound_when_max hγ hα hβ p0 (List.mem_toFinset.mp hp0) ?_ hγ_ub hβ_ub
          (fun q hq => by rcases hα_ub q hq with ⟨r, hr, hd⟩; exact ⟨r, hr.symm, hd⟩)
        intro q hq
        have := setDist_le gen (q := p0) hVαβ_ne (List.mem_append.mpr hq)
        omega
  rcases hα_ub p hp with ⟨q, hq, hd⟩
  refine ⟨q, hq, ?_⟩
  have hnat : wordDist gen p q ≤ 15 * m ^ 2 := le_trans hd hD_bound
  exact_mod_cast hnat

private lemma part1 :
    ∀ (G : Type) [Group G] (S : Type) (gen : S → G)
      (R : Finset (Word S × Word S)) (m : ℕ),
      IsDehnPresentation gen R m →
      IsDeltaHyperbolic gen (15 * (m : ℝ) ^ 2) := by
  intro G _ S gen R m hD
  by_cases hm : m ≤ 1
  · exact dehn_le_one_hyperbolic gen R m hD hm
  · exact dehn_ge_two_hyperbolic gen R m hD (by omega)

-- Counterexample to δ ≤ m / 8: G = Multiplicative (ZMod 6) with 1 generator and m = 6
private abbrev G6 := Multiplicative (ZMod 6)

private def gen6 : Unit → G6 := fun _ => Multiplicative.ofAdd (1 : ZMod 6)

private def R6 : Finset (Word Unit × Word Unit) :=
  {(List.replicate 4 ((), true), List.replicate 2 ((), false)),
   (List.replicate 4 ((), false), List.replicate 2 ((), true))}

private lemma evalWord_replicate_gen6 (n : ℕ) (b : Bool) :
    evalWord gen6 (List.replicate n ((), b)) =
      Multiplicative.ofAdd (if b then (n : ZMod 6) else -(n : ZMod 6)) := by
  induction n with
  | zero => simp [evalWord_nil, ofAdd_zero]
  | succ k ih =>
    rw [List.replicate_succ, evalWord_cons, ih]
    cases b <;> simp [gen6, evalLetter, ← ofAdd_neg, ← ofAdd_add, add_comm]

private lemma freely_reduced_unit_eq_replicate (w : Word Unit) (hred : IsFreelyReduced w) :
    ∀ (b : Bool), w ≠ [] → (w.head?).getD ((), b) = ((), b) →
      w = List.replicate w.length ((), b) := by
  induction w with
  | nil => intro _ hne _; exact absurd rfl hne
  | cons l ls ih =>
    intro b _ hhead
    rcases l with ⟨⟨⟩, b0⟩
    simp only [List.head?_cons, Option.getD_some, Prod.mk.injEq, true_and] at hhead
    subst b0
    cases ls with
    | nil => rfl
    | cons l2 rest =>
      rcases l2 with ⟨⟨⟩, b2⟩
      have hb2 : b2 = b := by
        by_contra hne
        have hinv : ((), b2) = invLetter ((), b) := by
          cases b <;> cases b2 <;> simp_all [invLetter]
        rw [hinv] at hred
        exact hred [] rest ((), b) rfl
      subst b2
      have hred_tail : IsFreelyReduced (((), b) :: rest) := by
        intro p s l' heq
        exact hred (((), b) :: p) s l' (by simpa using heq)
      have hih := ih hred_tail b (List.cons_ne_nil _ _) rfl
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (((), b) :: ·) hih

private lemma isDehn_G6 : IsDehnPresentation gen6 R6 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    have hpow : g = (gen6 ()) ^ (Multiplicative.toAdd g).val := by
      simp [gen6, ← ofAdd_nsmul]
    rw [hpow]
    have hmem : gen6 () ∈ Subgroup.closure (Set.range gen6) :=
      Subgroup.subset_closure ⟨(), rfl⟩
    exact Subgroup.pow_mem (Subgroup.closure (Set.range gen6)) hmem _
  · intro uv huv
    simp only [R6, Finset.mem_insert, Finset.mem_singleton] at huv
    rcases huv with rfl | rfl
    · refine ⟨?_, by decide, by decide⟩
      dsimp only
      rw [evalWord_replicate_gen6, evalWord_replicate_gen6]
      decide
    · refine ⟨?_, by decide, by decide⟩
      dsimp only
      rw [evalWord_replicate_gen6, evalWord_replicate_gen6]
      decide
  · intro w hne hred hev
    cases hw : w with
    | nil => exact absurd hw hne
    | cons l ls =>
      rcases l with ⟨⟨⟩, b⟩
      have hrep : w = List.replicate w.length ((), b) := by
        rw [hw]
        exact freely_reduced_unit_eq_replicate (((), b) :: ls) (hw ▸ hred) b
          (List.cons_ne_nil _ _) rfl
      rw [hrep, evalWord_replicate_gen6] at hev
      have hmod : (w.length : ZMod 6) = 0 := by
        have h1 : (if b then (w.length : ZMod 6) else -(w.length : ZMod 6)) = (0 : ZMod 6) :=
          Multiplicative.ofAdd.injective (by simpa [ofAdd_zero] using hev)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_eq_zero] at h1; exact h1
        · simp only [↓reduceIte] at h1; exact h1
      have hdvd : 6 ∣ w.length := (ZMod.natCast_eq_zero_iff w.length 6).mp hmod
      have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
      have hge4 : 4 ≤ w.length := by
        rcases hdvd with ⟨k, hk⟩
        have : 1 ≤ k := by omega
        omega
      have hinf : List.replicate 4 ((), b) <:+: w := by
        refine ⟨[], List.replicate (w.length - 4) ((), b), ?_⟩
        rw [List.nil_append, ← List.replicate_add, Nat.add_sub_cancel' hge4, ← hrep]
      cases b
      · exact ⟨(List.replicate 4 ((), false), List.replicate 2 ((), true)),
          by simp [R6], hw ▸ hinf⟩
      · exact ⟨(List.replicate 4 ((), true), List.replicate 2 ((), false)),
          by simp [R6], hw ▸ hinf⟩

private lemma wordDist_gen6_two (x : ZMod 6) :
    wordDist gen6 (Multiplicative.ofAdd x) (Multiplicative.ofAdd (x + 2)) = 2 := by
  have heq2 : Multiplicative.ofAdd x * evalWord gen6 [((), true), ((), true)] =
      Multiplicative.ofAdd (x + 2) := by
    simp [evalWord_cons, evalWord_nil, gen6, evalLetter, ← ofAdd_add]
    ring_nf
  apply le_antisymm (by simpa using wordDist_le_of_eq gen6 heq2)
  have hne : { n : ℕ | ∃ w : Word Unit, w.length = n ∧
      Multiplicative.ofAdd x * evalWord gen6 w = Multiplicative.ofAdd (x + 2) }.Nonempty :=
    ⟨2, [((), true), ((), true)], rfl, heq2⟩
  rcases Nat.sInf_mem hne with ⟨w, hwlen, hweq⟩
  change w.length = wordDist gen6 _ _ at hwlen
  rw [← hwlen]
  by_contra hlt
  have hle1 : w.length ≤ 1 := by omega
  cases w with
  | nil =>
    simp only [evalWord_nil, mul_one] at hweq
    have h0 : x = x + 2 := Multiplicative.ofAdd.injective hweq
    have : (2 : ZMod 6) = 0 := by
      have := congrArg (· - x) h0; simpa using this.symm
    exact absurd this (by decide)
  | cons l ls =>
    have hls : ls = [] := by
      simp only [List.length_cons] at hle1
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hls
    rcases l with ⟨⟨⟩, b⟩
    cases b
    · simp only [evalWord_cons, evalWord_nil, mul_one, gen6, evalLetter, Bool.false_eq_true,
        ↓reduceIte, ← ofAdd_neg, ← ofAdd_add] at hweq
      have h0 : x + -(1 : ZMod 6) = x + 2 := Multiplicative.ofAdd.injective hweq
      have : -(1 : ZMod 6) = 2 := add_left_cancel h0
      exact absurd this (by decide)
    · simp only [evalWord_cons, evalWord_nil, mul_one, gen6, evalLetter, ↓reduceIte,
        ← ofAdd_add] at hweq
      have h0 : x + (1 : ZMod 6) = x + 2 := Multiplicative.ofAdd.injective hweq
      have : (1 : ZMod 6) = 2 := add_left_cancel h0
      exact absurd this (by decide)

private lemma part2 :
    ∃ (G : Type) (_ : Group G) (S : Type) (_ : Fintype S) (gen : S → G)
      (R : Finset (Word S × Word S)) (m : ℕ),
      IsDehnPresentation gen R m ∧
      ¬ IsDeltaHyperbolic gen ((m : ℝ) / 8) := by
  refine ⟨G6, inferInstance, Unit, inferInstance, gen6, R6, 6, isDehn_G6, ?_⟩
  intro hhyp
  set a : G6 := Multiplicative.ofAdd (4 : ZMod 6)
  set b : G6 := Multiplicative.ofAdd (0 : ZMod 6)
  set c : G6 := Multiplicative.ofAdd (2 : ZMod 6)
  set w2 : Word Unit := [((), true), ((), true)]
  have hα : IsGeodesic gen6 b c w2 := by
    refine ⟨?_, ?_⟩
    · simp [b, c, w2, evalWord_cons, evalWord_nil, gen6, evalLetter, ← ofAdd_add]; decide
    · have := wordDist_gen6_two (0 : ZMod 6)
      simpa [b, c, w2] using this.symm
  have hβ : IsGeodesic gen6 c a w2 := by
    refine ⟨?_, ?_⟩
    · simp [c, a, w2, evalWord_cons, evalWord_nil, gen6, evalLetter, ← ofAdd_add]; decide
    · have := wordDist_gen6_two (2 : ZMod 6)
      have h22 : (2 : ZMod 6) + 2 = 4 := by decide
      rw [h22] at this
      simpa [c, a, w2] using this.symm
  have hγ : IsGeodesic gen6 a b w2 := by
    refine ⟨?_, ?_⟩
    · simp [a, b, w2, evalWord_cons, evalWord_nil, gen6, evalLetter, ← ofAdd_add]; decide
    · have := wordDist_gen6_two (4 : ZMod 6)
      have h42 : (4 : ZMod 6) + 2 = 0 := by decide
      rw [h42] at this
      simpa [a, b, w2] using this.symm
  set p : G6 := Multiplicative.ofAdd (1 : ZMod 6)
  have hp : p ∈ walkVertices gen6 b w2 := by
    simp [p, b, w2, walkVertices, gen6, evalLetter, ← ofAdd_add]
  rcases hhyp a b c w2 w2 w2 hα hβ hγ p hp with ⟨q, hq, hdist⟩
  have hqp : p ≠ q := by
    simp only [c, a, w2, walkVertices, gen6, evalLetter, ↓reduceIte, ← ofAdd_add,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    intro heq
    subst heq
    rcases hq with (h | h | h) | (h | h | h) <;>
      exact absurd (Multiplicative.ofAdd.injective h) (by decide)
  have hpos : 1 ≤ wordDist gen6 p q := by
    by_contra h0
    have hz : wordDist gen6 p q = 0 := by omega
    exact hqp ((wordDist_eq_zero_iff gen6 isDehn_G6.1 p q).mp hz)
  have h1 : (1 : ℝ) ≤ (wordDist gen6 p q : ℝ) := by exact_mod_cast hpos
  linarith

theorem main_proof :
    (∀ (G : Type) [Group G] (S : Type) (gen : S → G)
        (R : Finset (Word S × Word S)) (m : ℕ),
      IsDehnPresentation gen R m →
      IsDeltaHyperbolic gen (15 * (m : ℝ) ^ 2)) ∧
    (∃ (G : Type) (_ : Group G) (S : Type) (_ : Fintype S) (gen : S → G)
        (R : Finset (Word S × Word S)) (m : ℕ),
      IsDehnPresentation gen R m ∧
      ¬ IsDeltaHyperbolic gen ((m : ℝ) / 8)) :=
  ⟨part1, part2⟩

end MainTheorem

end
end Proof218650

theorem OMA.solution : type_of% @OMA.S_mo_218650.main :=
  Proof218650.main_proof
