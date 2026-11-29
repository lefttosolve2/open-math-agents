import OMAStatements.S_oeis_a323111
import Mathlib

namespace OMA.P_oeis_a323111

open OMA.S_oeis_a323111 Filter Asymptotics

/-!
## Part 1: Basic properties of `compsAux` and `compositions`
-/

private lemma length_le_sum_of_pos (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.sum_cons]
    have hx : 0 < x := hpos x (by simp)
    have ht : t.length ≤ t.sum := ih (fun y hy => hpos y (by simp [hy]))
    omega

private lemma mem_compsAux : ∀ (k m : ℕ) (l : List ℕ),
    l ∈ compsAux k m ↔ l.length ≤ k ∧ l.sum = m ∧ ∀ x ∈ l, 0 < x := by
  intro k
  induction k with
  | zero =>
    intro m l
    simp only [compsAux]
    split_ifs with hm
    · subst hm
      simp only [List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨rfl, _, _⟩; rfl
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hlen hsum _
      have hl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hl; exact hm hsum.symm
  | succ k ih =>
    intro m l
    simp only [compsAux]
    split_ifs with hm
    · subst hm
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hsum, hpos⟩
        have hlen := length_le_sum_of_pos l hpos
        exact List.length_eq_zero_iff.mp (by omega)
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, t, ht, rfl⟩
        rw [ih] at ht
        refine ⟨by simp; omega, ?_, ?_⟩
        · simp only [List.sum_cons, ht.2.1]; omega
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact ht.2.2 x hx
      · rintro ⟨hlen, hsum, hpos⟩
        cases l with
        | nil => exact absurd hsum.symm hm
        | cons x t =>
          have hx0 : 0 < x := hpos x (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨x - 1, by omega, t, ?_, ?_⟩
          · rw [ih]
            refine ⟨by simp at hlen; omega, by omega, fun y hy => hpos y (by simp [hy])⟩
          · simp; omega

private lemma nodup_compsAux : ∀ (k m : ℕ), (compsAux k m).Nodup := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [compsAux]
    split_ifs <;> simp
  | succ k ih =>
    intro m
    simp only [compsAux]
    split_ifs with hm
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => (ih _).map (fun a b h => (List.cons.inj h).2), ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne ?_
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      rintro _ ha _ hb rfl
      rw [List.mem_map] at ha hb
      rcases ha with ⟨_, _, h1⟩
      rcases hb with ⟨_, _, h2⟩
      have heq := (List.cons.inj (h1.trans h2.symm)).1
      omega

private lemma mem_compositions (m : ℕ) (l : List ℕ) :
    l ∈ compositions m ↔ l.sum = m ∧ ∀ x ∈ l, 0 < x := by
  unfold compositions
  rw [mem_compsAux]
  constructor
  · exact fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1 ▸ length_le_sum_of_pos l h2, h1, h2⟩

private lemma nodup_compositions (m : ℕ) : (compositions m).Nodup :=
  nodup_compsAux m m

private lemma compsAux_eq_compositions : ∀ m k : ℕ, m ≤ k →
    compsAux k m = compositions m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k hkm
    cases m with
    | zero =>
      cases k <;> simp [compositions, compsAux]
    | succ m =>
      cases k with
      | zero => omega
      | succ k =>
        conv_rhs => unfold compositions
        simp only [compsAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        refine List.flatMap_congr fun i hi => ?_
        rw [List.mem_range] at hi
        have hlt : m + 1 - (i + 1) < m + 1 := by omega
        rw [ih _ hlt k (by omega), ih _ hlt m (by omega)]

private lemma compositions_succ (m : ℕ) :
    compositions (m + 1) =
      (List.range (m + 1)).flatMap
        (fun i => (compositions (m - i)).map (fun l => (i + 1) :: l)) := by
  conv_lhs => unfold compositions
  simp only [compsAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  have heq : m + 1 - (i + 1) = m - i := by omega
  rw [heq, compsAux_eq_compositions (m - i) m (by omega)]

/-!
## Part 2: Exact counts for `compositions` and total length sum
-/

private def compCount (m : ℕ) : ℕ := (compositions m).length
private def compLenSum (m : ℕ) : ℕ := ((compositions m).map List.length).sum
private def compWeight (m : ℕ) : ℕ := ((compositions m).map (fun l => l.length + 1)).sum

private lemma list_sum_flatMap {α β : Type*} (L : List α) (f : α → List β) (g : β → ℕ) :
    ((L.flatMap f).map g).sum = (L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_range_eq (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma compCount_zero : compCount 0 = 1 := by decide

private lemma compCount_succ (m : ℕ) :
    compCount (m + 1) = ∑ j ∈ Finset.range (m + 1), compCount j := by
  unfold compCount
  rw [compositions_succ, List.length_flatMap]
  simp only [List.length_map]
  rw [list_sum_range_eq]
  rw [← Finset.sum_range_reflect (fun j => (compositions j).length) (m + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < m + 1 := Finset.mem_range.mp hi
  have heq : m + 1 - 1 - i = m - i := by omega
  rw [heq]

private lemma compCount_eq_pow : ∀ m : ℕ, 1 ≤ m → compCount m = 2 ^ (m - 1) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => decide
    | succ m =>
      rw [compCount_succ, Finset.sum_range_succ, ← compCount_succ, ih (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

private lemma compLenSum_zero : compLenSum 0 = 0 := by decide

private lemma compLenSum_succ (m : ℕ) :
    compLenSum (m + 1) = ∑ j ∈ Finset.range (m + 1), (compLenSum j + compCount j) := by
  unfold compLenSum compCount
  rw [compositions_succ, list_sum_flatMap]
  have hterm : ∀ i : ℕ,
      (((compositions (m - i)).map (fun l => (i + 1) :: l)).map List.length).sum =
      ((compositions (m - i)).map List.length).sum + (compositions (m - i)).length := by
    intro i
    have hmap : ∀ L : List (List ℕ),
        ((L.map (fun l => (i + 1) :: l)).map List.length).sum =
        (L.map List.length).sum + L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    exact hmap (compositions (m - i))
  simp_rw [hterm]
  rw [list_sum_range_eq]
  rw [← Finset.sum_range_reflect (fun j => ((compositions j).map List.length).sum + (compositions j).length) (m + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < m + 1 := Finset.mem_range.mp hi
  have heq : m + 1 - 1 - i = m - i := by omega
  rw [heq]

private lemma compLenSum_formula : ∀ m : ℕ, 1 ≤ m → 4 * compLenSum m = (m + 1) * 2 ^ m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => decide
    | succ m =>
      have hrec : compLenSum (m + 2) = compLenSum (m + 1) + compLenSum (m + 1) + compCount (m + 1) := by
        rw [compLenSum_succ (m + 1), Finset.sum_range_succ, ← compLenSum_succ m]
        omega
      have hc : compCount (m + 1) = 2 ^ m := compCount_eq_pow (m + 1) (by omega)
      have hl : 4 * compLenSum (m + 1) = (m + 2) * 2 ^ (m + 1) := ih (by omega)
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      nlinarith

private lemma compWeight_eq (m : ℕ) : compWeight m = compLenSum m + compCount m := by
  unfold compWeight compLenSum compCount
  have hL : ∀ L : List (List ℕ), (L.map (fun l => l.length + 1)).sum = (L.map List.length).sum + L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp [ih]; omega
  exact hL (compositions m)

private lemma compWeight_formula (n : ℕ) (hn : 2 ≤ n) :
    8 * compWeight (n - 1) = (n + 2) * 2 ^ n := by
  rw [compWeight_eq]
  have hl := compLenSum_formula (n - 1) (by omega)
  have hc := compCount_eq_pow (n - 1) (by omega)
  have h1 : n - 1 + 1 = n := by omega
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  have h3 : 2 ^ (n - 1) = 2 * 2 ^ (n - 1 - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [pow_succ, mul_comm]
  rw [h1] at hl
  nlinarith

/-!
## Part 3: Exponential upper bound on compositions with all parts `≥ 2`
-/

private def noOne (m : ℕ) : List (List ℕ) :=
  (compositions m).filter (fun l => decide (∀ x ∈ l, 2 ≤ x))

private lemma mem_noOne (m : ℕ) (l : List ℕ) :
    l ∈ noOne m ↔ l.sum = m ∧ ∀ x ∈ l, 2 ≤ x := by
  unfold noOne
  rw [List.mem_filter, mem_compositions, decide_eq_true_eq]
  constructor
  · exact fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨⟨h1, fun x hx => by have := h2 x hx; omega⟩, h2⟩

private lemma nodup_noOne (m : ℕ) : (noOne m).Nodup :=
  (nodup_compositions m).filter _

private lemma noOne_zero_len : (noOne 0).length = 1 := by decide
private lemma noOne_one_len : (noOne 1).length = 0 := by decide

private lemma noOne_succ_succ_len (m : ℕ) :
    (noOne (m + 2)).length = ∑ j ∈ Finset.range (m + 1), (noOne j).length := by
  have hlist :
      noOne (m + 2) =
        ((List.range (m + 2)).filter (fun i => decide (1 ≤ i))).flatMap
          (fun i => (noOne (m + 1 - i)).map (fun l => (i + 1) :: l)) := by
    unfold noOne
    rw [compositions_succ (m + 1)]
    have hfilt : ∀ (L : List ℕ),
        (L.flatMap (fun i => (compositions (m + 1 - i)).map (fun l => (i + 1) :: l))).filter
          (fun l => decide (∀ x ∈ l, 2 ≤ x)) =
        (L.filter (fun i => decide (1 ≤ i))).flatMap
          (fun i => ((compositions (m + 1 - i)).filter (fun l => decide (∀ x ∈ l, 2 ≤ x))).map (fun l => (i + 1) :: l)) := by
      intro L
      induction L with
      | nil => simp
      | cons i t ih =>
        rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
        by_cases hi : 1 ≤ i
        · simp only [decide_eq_true hi, ↓reduceIte, List.flatMap_cons]
          congr 1
          induction (compositions (m + 1 - i)) with
          | nil => simp
          | cons l tl ih2 =>
            simp only [List.map_cons, List.filter_cons, ih2]
            by_cases hl : ∀ x ∈ l, 2 ≤ x
            · have hl' : ∀ x ∈ (i + 1) :: l, 2 ≤ x := by
                intro x hx; rcases List.mem_cons.mp hx with rfl | hx; omega; exact hl x hx
              simp only [decide_eq_true hl, decide_eq_true hl', ↓reduceIte, List.map_cons]
            · have hl' : ¬ ∀ x ∈ (i + 1) :: l, 2 ≤ x := fun hall =>
                hl (fun x hx => hall x (List.mem_cons_of_mem _ hx))
              simp only [decide_eq_false hl, decide_eq_false hl', Bool.false_eq_true, ↓reduceIte]
        · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]
          have hnil : ((compositions (m + 1 - i)).map (fun l => (i + 1) :: l)).filter
              (fun l => decide (∀ x ∈ l, 2 ≤ x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro l hl
            rw [List.mem_map] at hl
            rcases hl with ⟨t', _, rfl⟩
            simp only [decide_eq_true_eq, not_forall]
            exact ⟨i + 1, by simp, by omega⟩
          rw [hnil, List.nil_append]
    exact hfilt (List.range (m + 2))
  rw [hlist, List.length_flatMap]
  simp only [List.length_map]
  have hr : (List.range (m + 2)).filter (fun i => decide (1 ≤ i)) =
      (List.range (m + 1)).map Nat.succ := by
    have h0 : List.range (m + 2) = 0 :: (List.range (m + 1)).map Nat.succ := List.range_succ_eq_map
    rw [h0, List.filter_cons]
    have hzero : decide (1 ≤ (0 : ℕ)) = false := rfl
    simp only [hzero, Bool.false_eq_true, ↓reduceIte, List.filter_map]
    have h1 : List.filter ((fun i => decide (1 ≤ i)) ∘ Nat.succ) (List.range (m + 1)) = List.range (m + 1) := by
      rw [List.filter_eq_self]
      intro a _; simp
    rw [h1]
  rw [hr, List.map_map]
  have hcomp : (fun x => (noOne (m + 1 - x)).length) ∘ Nat.succ =
      fun i => (noOne (m - i)).length := by
    ext i; simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 2; omega
  rw [hcomp, list_sum_range_eq]
  rw [← Finset.sum_range_reflect (fun j => (noOne j).length) (m + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < m + 1 := Finset.mem_range.mp hi
  have heq : m + 1 - 1 - i = m - i := by omega
  rw [heq]

private lemma noOne_len_bound : ∀ m : ℕ, ((noOne m).length : ℝ) ≤ (7 / 4 : ℝ) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [noOne_zero_len]
    | 1 => simp [noOne_one_len]; norm_num
    | 2 =>
      have h2 : (noOne 2).length = 1 := by decide
      rw [h2]; norm_num
    | m + 3 =>
      have hrec : (noOne (m + 3)).length = (noOne (m + 2)).length + (noOne (m + 1)).length := by
        rw [noOne_succ_succ_len (m + 1), Finset.sum_range_succ, ← noOne_succ_succ_len m]
      have h1 : ((noOne (m + 2)).length : ℝ) ≤ (7 / 4 : ℝ) ^ (m + 2) := ih (m + 2) (by omega)
      have h2 : ((noOne (m + 1)).length : ℝ) ≤ (7 / 4 : ℝ) ^ (m + 1) := ih (m + 1) (by omega)
      have hcast : ((noOne (m + 3)).length : ℝ) = ((noOne (m + 2)).length : ℝ) + ((noOne (m + 1)).length : ℝ) := by
        exact_mod_cast hrec
      rw [hcast]
      have hpos : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ (m + 1) := by positivity
      have halg : (7 / 4 : ℝ) ^ (m + 2) + (7 / 4 : ℝ) ^ (m + 1) ≤ (7 / 4 : ℝ) ^ (m + 3) := by
        have hstep : (7 / 4 : ℝ) ^ (m + 3) - ((7 / 4 : ℝ) ^ (m + 2) + (7 / 4 : ℝ) ^ (m + 1)) =
            (5 / 16 : ℝ) * (7 / 4 : ℝ) ^ (m + 1) := by ring
        linarith
      linarith

/-!
## Part 4: Splitting `a n` into compositions with `1 ∈ l` vs `1 ∉ l`
-/

private def insertAt (pos x : ℕ) (l : List ℕ) : List ℕ :=
  l.take pos ++ x :: l.drop pos

private lemma insertAt_sum (pos x : ℕ) (l : List ℕ) :
    (insertAt pos x l).sum = x + l.sum := by
  unfold insertAt
  rw [List.sum_append, List.sum_cons]
  have htd : (l.take pos).sum + (l.drop pos).sum = l.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

private lemma mem_insertAt {pos x y : ℕ} {l : List ℕ} :
    y ∈ insertAt pos x l ↔ y = x ∨ y ∈ l := by
  unfold insertAt
  rw [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | rfl | h)
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h)
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · rw [← List.take_append_drop pos l] at h
      rcases List.mem_append.mp h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)

private lemma insertAt_inj_of_not_mem {x : ℕ} {l1 l2 : List ℕ} {p1 p2 : ℕ}
    (hp1 : p1 ≤ l1.length) (hp2 : p2 ≤ l2.length)
    (hx1 : x ∉ l1) (hx2 : x ∉ l2)
    (heq : insertAt p1 x l1 = insertAt p2 x l2) :
    l1 = l2 ∧ p1 = p2 := by
  unfold insertAt at heq
  have hp : p1 = p2 := by
    by_contra hne
    wlog hlt : p1 < p2 generalizing p1 p2 l1 l2
    · exact this hp2 hp1 hx2 hx1 heq.symm (Ne.symm hne) (by omega)
    have hlen1 : (l1.take p1).length = p1 := List.length_take_of_le hp1
    have hget1 : (l1.take p1 ++ x :: l1.drop p1)[p1]? = some x := by
      rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; rfl
    have hlen2 : (l2.take p2).length = p2 := List.length_take_of_le hp2
    have hget2 : (l2.take p2 ++ x :: l2.drop p2)[p1]? = l2[p1]? := by
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    rw [heq] at hget1
    rw [hget2] at hget1
    exact hx2 (List.mem_of_getElem? hget1)
  subst hp
  have hlen1 : (l1.take p1).length = p1 := List.length_take_of_le hp1
  have hlen2 : (l2.take p1).length = p1 := List.length_take_of_le hp2
  have hpair := List.append_inj heq (hlen1.trans hlen2.symm)
  have htail : l1.drop p1 = l2.drop p1 := (List.cons.inj hpair.2).2
  refine ⟨?_, rfl⟩
  rw [← List.take_append_drop p1 l1, ← List.take_append_drop p1 l2, hpair.1, htail]

private lemma exists_insertAt_unique {x : ℕ} {l : List ℕ} (hx : x ∈ l)
    (huniq : l.count x = 1) :
    ∃ (p : ℕ) (l' : List ℕ), p ≤ l'.length ∧ x ∉ l' ∧ l = insertAt p x l' := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    by_cases hax : a = x
    · subst hax
      refine ⟨0, t, Nat.zero_le _, ?_, rfl⟩
      simp only [List.count_cons_self] at huniq
      intro hmem
      have hc : 0 < t.count a := List.count_pos_iff.mpr hmem
      omega
    · have hxt : x ∈ t := hx.resolve_left (Ne.symm hax)
      have hc : t.count x = 1 := by
        simpa [List.count_cons, hax] using huniq
      rcases ih hxt hc with ⟨p, l', hp, hnx, hteq⟩
      refine ⟨p + 1, a :: l', by simp; omega, ?_, ?_⟩
      · simp [Ne.symm hax, hnx]
      · unfold insertAt
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        exact congrArg (List.cons a) hteq

private lemma count_mul_le_sum (l : List ℕ) (x : ℕ) : l.count x * x ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.sum_cons]
    split_ifs with h
    · simp only [beq_iff_eq] at h
      subst h
      rw [Nat.add_mul, one_mul]
      omega
    · simp only [add_zero]; omega

private lemma mem_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  have hc : 1 ≤ l.count x := List.count_pos_iff.mpr hx
  have hm := count_mul_le_sum l x
  nlinarith

private lemma count_eq_one_of_gt_half {l : List ℕ} {x : ℕ} (hx : x ∈ l) (hgt : l.sum < 2 * x) :
    l.count x = 1 := by
  have hge : 1 ≤ l.count x := List.count_pos_iff.mpr hx
  have hm := count_mul_le_sum l x
  nlinarith

private lemma a_split (n : ℕ) :
    a n =
      ((compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∈ l))).length +
      ((compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∉ l))).length := by
  unfold a
  have hL : ∀ L : List (List ℕ),
      (L.filter (fun l => decide (spreadIs l n))).length =
      (L.filter (fun l => decide (spreadIs l n ∧ 1 ∈ l))).length +
      (L.filter (fun l => decide (spreadIs l n ∧ 1 ∉ l))).length := by
    intro L
    induction L with
    | nil => simp
    | cons l t ih =>
      simp only [List.filter_cons]
      by_cases hs : spreadIs l n <;> by_cases h1 : 1 ∈ l <;>
        simp [hs, h1, ih] <;> omega
  exact hL (compositions (2 * n))

private lemma withOne_exact (n : ℕ) (hn : 2 ≤ n) :
    ((compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∈ l))).length =
    (((compositions (n - 1)).filter (fun l => decide (1 ∈ l))).map (fun l => l.length + 1)).sum := by
  let S1 := (compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∈ l))
  let R1 := ((compositions (n - 1)).filter (fun l => decide (1 ∈ l))).flatMap
    (fun l' => (List.range (l'.length + 1)).map (fun p => insertAt p (n + 1) l'))
  have hR1_len : R1.length =
      (((compositions (n - 1)).filter (fun l => decide (1 ∈ l))).map (fun l => l.length + 1)).sum := by
    simp only [R1, List.length_flatMap, List.length_map, List.length_range]
  have hR1_nodup : R1.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro l' hl'
      rw [List.mem_filter, mem_compositions] at hl'
      have hnx : n + 1 ∉ l' := fun hm => by have := mem_le_sum hm; omega
      refine List.nodup_range.map_on ?_
      intro p1 hp1 p2 hp2 heq
      rw [List.mem_range] at hp1 hp2
      exact (insertAt_inj_of_not_mem (by omega) (by omega) hnx hnx heq).2
    · refine ((nodup_compositions (n - 1)).filter _).pairwise_of_forall_ne ?_
      intro l1 hl1 l2 hl2 hne
      rw [List.mem_filter, mem_compositions] at hl1 hl2
      have hnx1 : n + 1 ∉ l1 := fun hm => by have := mem_le_sum hm; omega
      have hnx2 : n + 1 ∉ l2 := fun hm => by have := mem_le_sum hm; omega
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      rintro _ ha _ hb rfl
      rw [List.mem_map] at ha hb
      rcases ha with ⟨p1, hp1, h1⟩
      rcases hb with ⟨p2, hp2, h2⟩
      rw [List.mem_range] at hp1 hp2
      exact hne (insertAt_inj_of_not_mem (by omega) (by omega) hnx1 hnx2 (h1.trans h2.symm)).1
  have hS1_nodup : S1.Nodup := (nodup_compositions (2 * n)).filter _
  have hiff : ∀ l : List ℕ, l ∈ S1 ↔ l ∈ R1 := by
    intro l
    simp only [S1, R1, List.mem_filter, mem_compositions, decide_eq_true_eq, List.mem_flatMap,
      List.mem_map, List.mem_range]
    constructor
    · rintro ⟨⟨hsum, hpos⟩, ⟨⟨a', ha', b', hb', hab, hbd⟩, h1⟩⟩
      have hb1 : b' = 1 := by
        have h1ge := (hbd 1 h1).1
        have hbpos := hpos b' hb'
        omega
      have ha_eq : a' = n + 1 := by omega
      subst ha_eq
      have hc : l.count (n + 1) = 1 := count_eq_one_of_gt_half ha' (by omega)
      rcases exists_insertAt_unique ha' hc with ⟨p, l', hp, hnx, rfl⟩
      refine ⟨l', ⟨⟨?_, ?_⟩, ?_⟩, p, by omega, rfl⟩
      · have hs := insertAt_sum p (n + 1) l'
        omega
      · intro x hx
        exact hpos x (mem_insertAt.mpr (Or.inr hx))
      · rcases mem_insertAt.mp h1 with h1eq | h1l'
        · omega
        · exact h1l'
    · rintro ⟨l', ⟨⟨hsum', hpos'⟩, h1'⟩, p, hp, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨⟨n + 1, mem_insertAt.mpr (Or.inl rfl), 1, mem_insertAt.mpr (Or.inr h1'), by omega, ?_⟩,
        mem_insertAt.mpr (Or.inr h1')⟩⟩
      · rw [insertAt_sum]; omega
      · intro x hx
        rcases mem_insertAt.mp hx with rfl | hx'
        · omega
        · exact hpos' x hx'
      · intro x hx
        rcases mem_insertAt.mp hx with rfl | hx'
        · omega
        · have hxpos := hpos' x hx'
          have hxle := mem_le_sum hx'
          omega
  rw [← hR1_len]
  have hperm : S1.Perm R1 := (List.perm_ext_iff_of_nodup hS1_nodup hR1_nodup).mpr hiff
  exact hperm.length_eq

private lemma withOne_bounds (n : ℕ) (hn : 2 ≤ n) :
    compWeight (n - 1) - n * (noOne (n - 1)).length ≤
      ((compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∈ l))).length ∧
    ((compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∈ l))).length ≤
      compWeight (n - 1) := by
  rw [withOne_exact n hn]
  have hsplit : compWeight (n - 1) =
      (((compositions (n - 1)).filter (fun l => decide (1 ∈ l))).map (fun l => l.length + 1)).sum +
      (((compositions (n - 1)).filter (fun l => decide (1 ∉ l))).map (fun l => l.length + 1)).sum := by
    unfold compWeight
    have hL : ∀ L : List (List ℕ),
        (L.map (fun l => l.length + 1)).sum =
        ((L.filter (fun l => decide (1 ∈ l))).map (fun l => l.length + 1)).sum +
        ((L.filter (fun l => decide (1 ∉ l))).map (fun l => l.length + 1)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons l t ih =>
        by_cases h1 : 1 ∈ l <;> simp [h1, ih] <;> omega
    exact hL (compositions (n - 1))
  have hfilt_eq : (compositions (n - 1)).filter (fun l => decide (1 ∉ l)) = noOne (n - 1) := by
    unfold noOne
    refine List.filter_congr fun l hl => ?_
    rw [mem_compositions] at hl
    by_cases h1 : 1 ∈ l
    · rw [decide_eq_false (not_not.mpr h1), decide_eq_false]
      intro hall; have := hall 1 h1; omega
    · rw [decide_eq_true h1, decide_eq_true]
      intro x hx
      have hpos := hl.2 x hx
      have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
      omega
  have hnoOne_sum_le :
      ((noOne (n - 1)).map (fun l => l.length + 1)).sum ≤ n * (noOne (n - 1)).length := by
    have hle : ∀ L : List (List ℕ), (∀ l ∈ L, l.length + 1 ≤ n) →
        (L.map (fun l => l.length + 1)).sum ≤ n * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons l t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hL l (by simp)
        have h2 := ih (fun x hx => hL x (by simp [hx]))
        nlinarith
    apply hle
    intro l hl
    rw [mem_noOne] at hl
    have hlen := length_le_sum_of_pos l (fun x hx => by have := hl.2 x hx; omega)
    omega
  rw [hfilt_eq] at hsplit
  omega

private lemma withoutOne_upper (n : ℕ) :
    ((compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∉ l))).length ≤
      n * ∑ m ∈ Finset.range (n + 1), (noOne m).length := by
  let S2 := (compositions (2 * n)).filter (fun l => decide (spreadIs l n ∧ 1 ∉ l))
  let B := (List.range (n + 1)).flatMap (fun b =>
    (noOne (n - b)).flatMap (fun l' =>
      (List.range n).map (fun p => insertAt p (b + n) l')))
  have hsub : ∀ l ∈ S2, l ∈ B := by
    intro l hl
    simp only [S2, List.mem_filter, mem_compositions, decide_eq_true_eq] at hl
    rcases hl with ⟨⟨hsum, hpos⟩, ⟨⟨a', ha', b', hb', hab, hbd⟩, h1⟩⟩
    have hb2 : 2 ≤ b' := by
      have hbp := hpos b' hb'
      have hbne : b' ≠ 1 := fun h => h1 (h ▸ hb')
      omega
    have hble : b' ≤ n := by
      have h1' : a' ≤ 2 * n := hsum ▸ mem_le_sum ha'
      omega
    have ha_eq : a' = b' + n := hab
    subst ha_eq
    have hc : l.count (b' + n) = 1 := count_eq_one_of_gt_half ha' (by omega)
    rcases exists_insertAt_unique ha' hc with ⟨p, l', hp, hnx, rfl⟩
    have hl'_sum : l'.sum = n - b' := by
      have hs := insertAt_sum p (b' + n) l'
      omega
    have hl'_ge2 : ∀ x ∈ l', 2 ≤ x := by
      intro x hx
      have hxm : x ∈ insertAt p (b' + n) l' := mem_insertAt.mpr (Or.inr hx)
      have hxb := (hbd x hxm).1
      omega
    have hl'_len : l'.length < n := by
      have hlen := length_le_sum_of_pos l' (fun x hx => by have := hl'_ge2 x hx; omega)
      omega
    simp only [B, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨b', by omega, l', (mem_noOne (n - b') l').mpr ⟨hl'_sum, hl'_ge2⟩, p, by omega, rfl⟩
  have hcard : S2.length ≤ B.length := by
    have hnd : S2.Nodup := (nodup_compositions (2 * n)).filter _
    have hsub_fin : S2.toFinset ⊆ B.toFinset := by
      intro l hl
      exact List.mem_toFinset.mpr (hsub l (List.mem_toFinset.mp hl))
    have hc := Finset.card_le_card hsub_fin
    rw [List.toFinset_card_of_nodup hnd] at hc
    exact le_trans hc (List.toFinset_card_le B)
  have hBlen : B.length = n * ∑ m ∈ Finset.range (n + 1), (noOne m).length := by
    simp only [B, List.length_flatMap, List.length_map, List.length_range]
    have h1 : ∀ b : ℕ, ((noOne (n - b)).map (fun _ => n)).sum = n * (noOne (n - b)).length := by
      intro b
      induction (noOne (n - b)) with
      | nil => simp
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    simp_rw [h1]
    rw [list_sum_range_eq, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_range_reflect (fun m => (noOne m).length) (n + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < n + 1 := Finset.mem_range.mp hi
    have heq : n + 1 - 1 - i = n - i := by omega
    rw [heq]
  exact hBlen ▸ hcard

/-!
## Part 5: Asymptotic equivalence `a n ~ n * 2^n / 8`
-/

private lemma sum_pow_seven_fourths (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (7 / 4 : ℝ) ^ m ≤ 4 * (7 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (7 / 4 : ℝ) ^ (n + 1) = (7 / 4 : ℝ) * (7 / 4 : ℝ) ^ n := by ring
    have hpos : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ n := by positivity
    linarith

private lemma proof_main : type_of% @OMA.S_oeis_a323111.main := by
  rw [isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    positivity
  have hlim_zero :
      Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ) + 40 * (7 / 8 : ℝ) ^ n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have h2 : Tendsto (fun n : ℕ => 40 * (7 / 8 : ℝ) ^ n) atTop (nhds 0) := by
      have hp : Tendsto (fun n : ℕ => (7 / 8 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hp.const_mul (40 : ℝ)
    simpa using h1.add h2
  rw [Metric.tendsto_atTop] at hlim_zero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim_zero ε hε
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hε_bound := hN n hnN
  rw [Real.dist_eq, sub_zero] at hε_bound
  have hpos_err : 0 ≤ (2 : ℝ) / (n : ℝ) + 40 * (7 / 8 : ℝ) ^ n := by positivity
  rw [abs_of_nonneg hpos_err] at hε_bound
  have hsp := a_split n
  have h1b := withOne_bounds n hn2
  have h2b := withoutOne_upper n
  have hW : (8 : ℝ) * (compWeight (n - 1) : ℝ) = ((n : ℝ) + 2) * (2 : ℝ) ^ n := by
    exact_mod_cast compWeight_formula n hn2
  have hno1 : ((noOne (n - 1)).length : ℝ) ≤ (7 / 4 : ℝ) ^ n := by
    have hle := noOne_len_bound (n - 1)
    have hpow : (7 / 4 : ℝ) ^ (n - 1) ≤ (7 / 4 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsum_no1 : (∑ m ∈ Finset.range (n + 1), ((noOne m).length : ℝ)) ≤ 4 * (7 / 4 : ℝ) ^ n := by
    calc ∑ m ∈ Finset.range (n + 1), ((noOne m).length : ℝ)
        ≤ ∑ m ∈ Finset.range (n + 1), (7 / 4 : ℝ) ^ m :=
          Finset.sum_le_sum fun m _ => noOne_len_bound m
      _ ≤ 4 * (7 / 4 : ℝ) ^ n := sum_pow_seven_fourths n
  have ha_lo : (compWeight (n - 1) : ℝ) - (n : ℝ) * ((noOne (n - 1)).length : ℝ) ≤ (a n : ℝ) := by
    have hnat : compWeight (n - 1) ≤ a n + n * (noOne (n - 1)).length := by omega
    have hr : (compWeight (n - 1) : ℝ) ≤ (a n : ℝ) + (n : ℝ) * ((noOne (n - 1)).length : ℝ) := by
      exact_mod_cast hnat
    linarith
  have ha_hi : (a n : ℝ) ≤ (compWeight (n - 1) : ℝ) + (n : ℝ) * (∑ m ∈ Finset.range (n + 1), ((noOne m).length : ℝ)) := by
    have hnat : a n ≤ compWeight (n - 1) + n * ∑ m ∈ Finset.range (n + 1), (noOne m).length := by omega
    have hr : (a n : ℝ) ≤ (compWeight (n - 1) : ℝ) + (n : ℝ) * (∑ m ∈ Finset.range (n + 1), ((noOne m).length : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hden_pos : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ n / 8 := by positivity
  have hdiff_abs : |(a n : ℝ) - (n : ℝ) * (2 : ℝ) ^ n / 8| ≤
      2 * (2 : ℝ) ^ n / 8 + 4 * (n : ℝ) * (7 / 4 : ℝ) ^ n := by
    rw [abs_le]
    have hW' : (compWeight (n - 1) : ℝ) = ((n : ℝ) + 2) * (2 : ℝ) ^ n / 8 := by linarith
    have h74_nn : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ n := by positivity
    constructor
    · nlinarith
    · nlinarith
  rw [Real.dist_eq, Pi.div_apply]
  have hdiv_sub : (a n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n / 8) - 1 =
      ((a n : ℝ) - (n : ℝ) * (2 : ℝ) ^ n / 8) / ((n : ℝ) * (2 : ℝ) ^ n / 8) := by
    field_simp
  rw [hdiv_sub, abs_div, abs_of_pos hden_pos]
  have hdiv_le :
      |(a n : ℝ) - (n : ℝ) * (2 : ℝ) ^ n / 8| / ((n : ℝ) * (2 : ℝ) ^ n / 8) ≤
      (2 : ℝ) / (n : ℝ) + 40 * (7 / 8 : ℝ) ^ n := by
    rw [div_le_iff₀ hden_pos]
    have h78 : (7 / 8 : ℝ) ^ n * (2 : ℝ) ^ n = (7 / 4 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have hrhs : ((2 : ℝ) / (n : ℝ) + 40 * (7 / 8 : ℝ) ^ n) * ((n : ℝ) * (2 : ℝ) ^ n / 8) =
        2 * (2 : ℝ) ^ n / 8 + 5 * (n : ℝ) * (7 / 4 : ℝ) ^ n := by
      have h1 : (2 : ℝ) / (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n / 8) = 2 * (2 : ℝ) ^ n / 8 := by
        field_simp
      have h2 : 40 * (7 / 8 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ n / 8) =
          5 * (n : ℝ) * ((7 / 8 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
      rw [add_mul, h1, h2, h78]
    rw [hrhs]
    have hnn : 0 ≤ (n : ℝ) * (7 / 4 : ℝ) ^ n := by positivity
    linarith
  linarith

end OMA.P_oeis_a323111

theorem OMA.solution : type_of% @OMA.S_oeis_a323111.main :=
  OMA.P_oeis_a323111.proof_main
