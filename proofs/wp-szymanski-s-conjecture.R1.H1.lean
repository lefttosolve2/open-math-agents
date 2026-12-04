import OMAReductions.R_wp_szymanski_s_conjecture_R1

namespace OMA_Szymanski_H1

open OMA.S_wp_szymanski_s_conjecture

/-! ### Part 1: `n = 1` -/

private lemma adj_one {u v : Fin 1 → Bool} (h : u ≠ v) : (hypercube 1).Adj u v := by
  change hammingDist u v = 1
  have hne : u 0 ≠ v 0 := by
    intro heq
    apply h
    funext i
    fin_cases i
    exact heq
  rw [hammingDist]
  have heq : (Finset.univ.filter fun i : Fin 1 => u i ≠ v i) = {0} := by
    ext i; fin_cases i; simp [hne]
  rw [heq]; simp

private lemma routable_one (σ : Equiv.Perm (Fin 1 → Bool)) : IsRoutable 1 σ := by
  refine ⟨fun v => if h : v = σ v then (SimpleGraph.Walk.nil.copy rfl h)
    else SimpleGraph.Walk.cons (adj_one h) .nil, ?_⟩
  intro u v huv d hdu hdv
  by_cases hu : u = σ u
  · simp only [dif_pos hu, SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_nil,
      List.not_mem_nil] at hdu
  · by_cases hv : v = σ v
    · simp only [dif_pos hv, SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_nil,
        List.not_mem_nil] at hdv
    · simp only [hu, hv, ↓reduceDIte, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
        List.mem_singleton] at hdu hdv
      have hf : u = v := by
        have h1 : d.fst = u := by rw [hdu]
        have h2 : d.fst = v := by rw [hdv]
        exact h1.symm.trans h2
      exact huv hf

/-! ### Part 2: The 204-case load-2 routing lemma on `Q_2` -/

private def toFin4 (x : Fin 2 → Bool) : Fin 4 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0), by cases x 0 <;> cases x 1 <;> decide⟩

private def ofFin4 (k : Fin 4) : Fin 2 → Bool :=
  fun i => if i.val = 0 then (k.val % 2 == 1) else (k.val / 2 == 1)

private lemma toFin4_ofFin4 (k : Fin 4) : toFin4 (ofFin4 k) = k := by
  fin_cases k <;> decide

private lemma ofFin4_toFin4 (x : Fin 2 → Bool) : ofFin4 (toFin4 x) = x := by
  funext i
  fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [toFin4, ofFin4, h0, h1]

private lemma toFin4_injective : Function.Injective toFin4 := by
  intro x y h
  have := congrArg ofFin4 h
  rwa [ofFin4_toFin4, ofFin4_toFin4] at this

private def loadOk (s0 s1 s2 s3 : Fin 4) : Bool :=
  (List.finRange 4).all fun w =>
    decide (((if s0 == w then 1 else 0) + (if s1 == w then 1 else 0) +
             (if s2 == w then 1 else 0) + (if s3 == w then 1 else 0)) ≤ 2)

private def flip0 (x : Fin 4) : Fin 4 :=
  ⟨x.val ^^^ 1, by fin_cases x <;> decide⟩

private def flip1 (x : Fin 4) : Fin 4 :=
  ⟨x.val ^^^ 2, by fin_cases x <;> decide⟩

private def darts2 (u v : Fin 4) (r : Bool) : List (Fin 4 × Fin 4) :=
  let b0 := u.val % 2 != v.val % 2
  let b1 := u.val / 2 != v.val / 2
  if b0 && b1 then
    let m := if r then flip1 u else flip0 u
    [(u, m), (m, v)]
  else if b0 || b1 then
    [(u, v)]
  else
    []

private def allDistinct (l : List (Fin 4 × Fin 4)) : Bool :=
  match l with
  | [] => true
  | x :: xs => (!decide (x ∈ xs)) && allDistinct xs

private lemma nodup_of_allDistinct : ∀ l : List (Fin 4 × Fin 4), allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, nodup_of_allDistinct xs h.2⟩

private def disjoint4 (s0 s1 s2 s3 : Fin 4) (r0 r1 r2 r3 : Bool) : Bool :=
  allDistinct (darts2 s0 0 r0 ++ darts2 s1 1 r1 ++ darts2 s2 2 r2 ++ darts2 s3 3 r3)

private lemma exists_choice_q2 :
    ∀ s0 s1 s2 s3 : Fin 4, loadOk s0 s1 s2 s3 = true →
      ∃ r0 r1 r2 r3 : Bool, disjoint4 s0 s1 s2 s3 r0 r1 r2 r3 = true := by
  decide

private lemma adj2_of_bits {u v : Fin 2 → Bool}
    (h : (u 0 ≠ v 0 ∧ u 1 = v 1) ∨ (u 0 = v 0 ∧ u 1 ≠ v 1)) : (hypercube 2).Adj u v := by
  change hammingDist u v = 1
  rw [hammingDist]
  have hcard : (Finset.univ.filter fun i : Fin 2 => u i ≠ v i).card = 1 := by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : (Finset.univ.filter fun i : Fin 2 => u i ≠ v i) = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [this]; simp
    · have : (Finset.univ.filter fun i : Fin 2 => u i ≠ v i) = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [this]; simp
  exact hcard

private def flipBit0 (u : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i => if i = 0 then !u 0 else u 1

private def flipBit1 (u : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i => if i = 0 then u 0 else !u 1

private lemma toFin4_flipBit0 (u : Fin 2 → Bool) : toFin4 (flipBit0 u) = flip0 (toFin4 u) := by
  cases h0 : u 0 <;> cases h1 : u 1 <;> simp [toFin4, flipBit0, flip0, h0, h1]

private lemma toFin4_flipBit1 (u : Fin 2 → Bool) : toFin4 (flipBit1 u) = flip1 (toFin4 u) := by
  cases h0 : u 0 <;> cases h1 : u 1 <;> simp [toFin4, flipBit1, flip1, h0, h1]

private def q2Walk (u v : Fin 2 → Bool) (r : Bool) : (hypercube 2).Walk u v :=
  if h0 : u 0 ≠ v 0 then
    if h1 : u 1 ≠ v 1 then
      if r then
        let m := flipBit1 u
        have hm1 : (hypercube 2).Adj u m := adj2_of_bits (Or.inr ⟨rfl, by simp [m, flipBit1]⟩)
        have hm2 : (hypercube 2).Adj m v := adj2_of_bits (Or.inl ⟨by simpa [m, flipBit1] using h0,
          by simp [m, flipBit1]; cases hu1 : u 1 <;> cases hv1 : v 1 <;> simp_all⟩)
        .cons hm1 (.cons hm2 .nil)
      else
        let m := flipBit0 u
        have hm1 : (hypercube 2).Adj u m := adj2_of_bits (Or.inl ⟨by simp [m, flipBit0], rfl⟩)
        have hm2 : (hypercube 2).Adj m v := adj2_of_bits (Or.inr ⟨
          by simp [m, flipBit0]; cases hu0 : u 0 <;> cases hv0 : v 0 <;> simp_all,
          by simpa [m, flipBit0] using h1⟩)
        .cons hm1 (.cons hm2 .nil)
    else
      .cons (adj2_of_bits (Or.inl ⟨h0, not_ne_iff.mp h1⟩)) .nil
  else
    if h1 : u 1 ≠ v 1 then
      .cons (adj2_of_bits (Or.inr ⟨not_ne_iff.mp h0, h1⟩)) .nil
    else
      SimpleGraph.Walk.nil.copy rfl (by
        funext i; fin_cases i
        · exact not_ne_iff.mp h0
        · exact not_ne_iff.mp h1)

private lemma q2Walk_darts_map (u v : Fin 2 → Bool) (r : Bool) :
    (q2Walk u v r).darts.map (fun d => (toFin4 d.fst, toFin4 d.snd)) =
      darts2 (toFin4 u) (toFin4 v) r := by
  have hu : u = ofFin4 (toFin4 u) := (ofFin4_toFin4 u).symm
  have hv : v = ofFin4 (toFin4 v) := (ofFin4_toFin4 v).symm
  generalize hk1 : toFin4 u = k1 at hu
  generalize hk2 : toFin4 v = k2 at hv
  subst hu; subst hv
  fin_cases k1 <;> fin_cases k2 <;> cases r <;>
    simp [q2Walk, darts2, toFin4, ofFin4, flipBit0, flipBit1, flip0, flip1]

private lemma loadOk_of_card_le_two (s : Fin 4 → Fin 4)
    (hload : ∀ w : Fin 4, (Finset.univ.filter fun i : Fin 4 => s i = w).card ≤ 2) :
    loadOk (s 0) (s 1) (s 2) (s 3) = true := by
  rw [loadOk, List.all_eq_true]
  intro w _
  rw [decide_eq_true_eq]
  have hsum : (Finset.univ.filter fun i : Fin 4 => s i = w).card =
      (if s 0 == w then 1 else 0) + (if s 1 == w then 1 else 0) +
      (if s 2 == w then 1 else 0) + (if s 3 == w then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp [beq_iff_eq]
  rw [← hsum]
  exact hload w

private lemma q2_load2_routable (s : (Fin 2 → Bool) → (Fin 2 → Bool))
    (hload : ∀ u : Fin 2 → Bool, (Finset.univ.filter fun y : Fin 2 → Bool => s y = u).card ≤ 2) :
    ∃ W : ∀ y : Fin 2 → Bool, (hypercube 2).Walk (s y) y,
      ∀ y1 y2, y1 ≠ y2 → (W y1).darts.Disjoint (W y2).darts := by
  let sf : Fin 4 → Fin 4 := fun i => toFin4 (s (ofFin4 i))
  have hsf : ∀ w : Fin 4, (Finset.univ.filter fun i : Fin 4 => sf i = w).card ≤ 2 := by
    intro w
    have hcard : (Finset.univ.filter fun i : Fin 4 => sf i = w).card =
        (Finset.univ.filter fun y : Fin 2 → Bool => s y = ofFin4 w).card := by
      refine Finset.card_bij (fun i _ => ofFin4 i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sf] at hi ⊢
        exact toFin4_injective (hi.trans (toFin4_ofFin4 w).symm)
      · intro i1 _ i2 _ heq
        have := congrArg toFin4 heq
        rwa [toFin4_ofFin4, toFin4_ofFin4] at this
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨toFin4 y, ?_, ofFin4_toFin4 y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sf]
        rw [ofFin4_toFin4, hy, toFin4_ofFin4]
    rw [hcard]
    exact hload (ofFin4 w)
  obtain ⟨r0, r1, r2, r3, hdisj⟩ := exists_choice_q2 (sf 0) (sf 1) (sf 2) (sf 3)
    (loadOk_of_card_le_two sf hsf)
  let rFun : Fin 4 → Bool := ![r0, r1, r2, r3]
  refine ⟨fun y => q2Walk (s y) y (rFun (toFin4 y)), ?_⟩
  have hnodup : (darts2 (sf 0) 0 r0 ++ darts2 (sf 1) 1 r1 ++ darts2 (sf 2) 2 r2 ++
      darts2 (sf 3) 3 r3).Nodup := nodup_of_allDistinct _ hdisj
  have hpair_disj : ∀ i j : Fin 4, i ≠ j →
      (darts2 (sf i) i (rFun i)).Disjoint (darts2 (sf j) j (rFun j)) := by
    intro i j hij
    have hnd := hnodup
    have h01 : (darts2 (sf 0) 0 r0).Disjoint (darts2 (sf 1) 1 r1) :=
      List.disjoint_iff_ne.mpr (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).2.2
    have h01_2 : (darts2 (sf 0) 0 r0 ++ darts2 (sf 1) 1 r1).Disjoint (darts2 (sf 2) 2 r2) :=
      List.disjoint_iff_ne.mpr (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
    have h012_3 : (darts2 (sf 0) 0 r0 ++ darts2 (sf 1) 1 r1 ++ darts2 (sf 2) 2 r2).Disjoint
        (darts2 (sf 3) 3 r3) := List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
    fin_cases i <;> fin_cases j <;> simp only [rFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons]
    all_goals first
      | exact absurd rfl hij
      | exact h01
      | exact h01.symm
      | exact fun x hx => h01_2 (List.mem_append_left _ hx)
      | exact fun x hx hy => h01_2 (List.mem_append_left _ hy) hx
      | exact fun x hx => h01_2 (List.mem_append_right _ hx)
      | exact fun x hx hy => h01_2 (List.mem_append_right _ hy) hx
      | exact fun x hx => h012_3 (List.mem_append_left _ (List.mem_append_left _ hx))
      | exact fun x hx hy => h012_3 (List.mem_append_left _ (List.mem_append_left _ hy)) hx
      | exact fun x hx => h012_3 (List.mem_append_left _ (List.mem_append_right _ hx))
      | exact fun x hx hy => h012_3 (List.mem_append_left _ (List.mem_append_right _ hy)) hx
      | exact fun x hx => h012_3 (List.mem_append_right _ hx)
      | exact fun x hx hy => h012_3 (List.mem_append_right _ hy) hx
  intro y1 y2 hyne d hd1 hd2
  have hne4 : toFin4 y1 ≠ toFin4 y2 := fun h => hyne (toFin4_injective h)
  have hm1 : (toFin4 d.fst, toFin4 d.snd) ∈ darts2 (sf (toFin4 y1)) (toFin4 y1) (rFun (toFin4 y1)) := by
    have heq : sf (toFin4 y1) = toFin4 (s y1) := by simp [sf, ofFin4_toFin4]
    rw [heq, ← q2Walk_darts_map]
    exact List.mem_map_of_mem hd1
  have hm2 : (toFin4 d.fst, toFin4 d.snd) ∈ darts2 (sf (toFin4 y2)) (toFin4 y2) (rFun (toFin4 y2)) := by
    have heq : sf (toFin4 y2) = toFin4 (s y2) := by simp [sf, ofFin4_toFin4]
    rw [heq, ← q2Walk_darts_map]
    exact List.mem_map_of_mem hd2
  exact hpair_disj (toFin4 y1) (toFin4 y2) hne4 hm1 hm2

/-! ### Part 3: `n = 2` (immediate corollary of load-2 lemma) -/

private lemma routable_two (σ : Equiv.Perm (Fin 2 → Bool)) : IsRoutable 2 σ := by
  have hload : ∀ u : Fin 2 → Bool, (Finset.univ.filter fun y : Fin 2 → Bool => σ.symm y = u).card ≤ 2 := by
    intro u
    have hsub : (Finset.univ.filter fun y : Fin 2 → Bool => σ.symm y = u) ⊆ {σ u} := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [← hy]
    exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨W, hW⟩ := q2_load2_routable (fun y => σ.symm y) hload
  refine ⟨fun v => (W (σ v)).copy (σ.symm_apply_apply v) rfl, ?_⟩
  intro u v huv d hdu hdv
  simp only [SimpleGraph.Walk.darts_copy] at hdu hdv
  exact hW (σ u) (σ v) (fun h => huv (σ.injective h)) hdu hdv

/-! ### Part 4: `n = 3` (1-step bit-0 crossing + two load-2 `Q_2` routings) -/

private def cons3 (c : Bool) (x : Fin 2 → Bool) : Fin 3 → Bool :=
  Fin.cons c x

private def tail3 (v : Fin 3 → Bool) : Fin 2 → Bool :=
  Fin.tail v

private lemma cons3_tail3 (v : Fin 3 → Bool) : cons3 (v 0) (tail3 v) = v := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

private lemma cons3_zero (c : Bool) (x : Fin 2 → Bool) : cons3 c x 0 = c := rfl

private lemma tail3_cons3 (c : Bool) (x : Fin 2 → Bool) : tail3 (cons3 c x) = x := by
  funext j; rfl

private lemma adj_cons3_same (c : Bool) {u v : Fin 2 → Bool} (h : (hypercube 2).Adj u v) :
    (hypercube 3).Adj (cons3 c u) (cons3 c v) := by
  change hammingDist (cons3 c u) (cons3 c v) = 1
  change hammingDist u v = 1 at h
  rw [hammingDist] at h ⊢
  have heq : (Finset.univ.filter fun i : Fin 3 => cons3 c u i ≠ cons3 c v i) =
      (Finset.univ.filter fun j : Fin 2 => u j ≠ v j).map (Fin.succEmb 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine Fin.cases ?_ ?_ i
    · simp [cons3]
    · intro j
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, he⟩
        have := Fin.succ_injective _ he
        subst this
        exact hk
  rw [heq, Finset.card_map]
  exact h

private lemma adj_cons3_cross {b b' : Bool} (h : b ≠ b') (x : Fin 2 → Bool) :
    (hypercube 3).Adj (cons3 b x) (cons3 b' x) := by
  change hammingDist (cons3 b x) (cons3 b' x) = 1
  rw [hammingDist]
  have heq : (Finset.univ.filter fun i : Fin 3 => cons3 b x i ≠ cons3 b' x i) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.cases ?_ ?_ i
    · simp [cons3, h]
    · intro j; simp [cons3]
  rw [heq]
  simp

private def liftWalk (c : Bool) :
    ∀ {u v : Fin 2 → Bool}, (hypercube 2).Walk u v → (hypercube 3).Walk (cons3 c u) (cons3 c v)
  | _, _, .nil => .nil
  | _, _, .cons h w => .cons (adj_cons3_same c h) (liftWalk c w)

private lemma mem_darts_liftWalk (c : Bool) {u v : Fin 2 → Bool}
    (w : (hypercube 2).Walk u v) {d : (hypercube 3).Dart} (hd : d ∈ (liftWalk c w).darts) :
    d.fst 0 = c ∧ d.snd 0 = c ∧
      ∃ d' ∈ w.darts, d'.fst = tail3 d.fst ∧ d'.snd = tail3 d.snd := by
  induction w with
  | nil => simp [liftWalk] at hd
  | cons h w ih =>
      simp only [liftWalk, SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · refine ⟨rfl, rfl, ⟨(_, _), h⟩, List.mem_cons_self, ?_, ?_⟩
        · exact (tail3_cons3 c _).symm
        · exact (tail3_cons3 c _).symm
      · obtain ⟨h1, h2, d', hd', hf, hs⟩ := ih hd
        exact ⟨h1, h2, d', List.mem_cons_of_mem _ hd', hf, hs⟩

private def crossWalk (b b' : Bool) (x : Fin 2 → Bool) :
    (hypercube 3).Walk (cons3 b x) (cons3 b' x) :=
  if h : b = b' then
    SimpleGraph.Walk.nil.copy rfl (by rw [h])
  else
    .cons (adj_cons3_cross h x) .nil

private lemma mem_darts_crossWalk (b b' : Bool) (x : Fin 2 → Bool)
    {d : (hypercube 3).Dart} (hd : d ∈ (crossWalk b b' x).darts) :
    d.fst 0 ≠ d.snd 0 ∧ d.fst = cons3 b x := by
  unfold crossWalk at hd
  split_ifs at hd with h
  · simp at hd
  · simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd
    subst hd
    exact ⟨h, rfl⟩

private lemma routable_three (σ : Equiv.Perm (Fin 3 → Bool)) : IsRoutable 3 σ := by
  have hload : ∀ c : Bool, ∀ u : Fin 2 → Bool,
      (Finset.univ.filter fun y : Fin 2 → Bool => tail3 (σ.symm (cons3 c y)) = u).card ≤ 2 := by
    intro c u
    have hcard : (Finset.univ.filter fun y : Fin 2 → Bool => tail3 (σ.symm (cons3 c y)) = u).card ≤
        ({cons3 false u, cons3 true u} : Finset (Fin 3 → Bool)).card := by
      refine Finset.card_le_card_of_injOn (fun y => σ.symm (cons3 c y)) ?_ ?_
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        have heq := cons3_tail3 (σ.symm (cons3 c y))
        rw [hy] at heq
        cases h0 : (σ.symm (cons3 c y)) 0
        · left; rw [← heq, h0]
        · right; rw [← heq, h0]
      · intro y1 _ y2 _ heq
        have h1 : cons3 c y1 = cons3 c y2 := σ.symm.injective heq
        have h2 := congrArg tail3 h1
        simpa [tail3_cons3] using h2
    exact hcard.trans (Finset.card_le_two)
  obtain ⟨Wf, hWf⟩ := q2_load2_routable (fun y => tail3 (σ.symm (cons3 false y))) (hload false)
  obtain ⟨Wt, hWt⟩ := q2_load2_routable (fun y => tail3 (σ.symm (cons3 true y))) (hload true)
  let W : ∀ c : Bool, ∀ y : Fin 2 → Bool,
      (hypercube 2).Walk (tail3 (σ.symm (cons3 c y))) y :=
    fun c => Bool.rec Wf Wt c
  have hW : ∀ c y1 y2, y1 ≠ y2 → (W c y1).darts.Disjoint (W c y2).darts := by
    intro c; cases c
    · exact hWf
    · exact hWt
  let route : ∀ v : Fin 3 → Bool, (hypercube 3).Walk v (σ v) := fun v =>
    let c := (σ v) 0
    let y := tail3 (σ v)
    have hσv : cons3 c y = σ v := cons3_tail3 (σ v)
    have hv : cons3 (v 0) (tail3 (σ.symm (cons3 c y))) = v := by
      rw [hσv, σ.symm_apply_apply, cons3_tail3]
    ((crossWalk (v 0) c (tail3 (σ.symm (cons3 c y)))).append (liftWalk c (W c y))).copy hv hσv
  refine ⟨route, ?_⟩
  intro u v huv d hdu hdv
  simp only [route, SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_append,
    List.mem_append] at hdu hdv
  rcases hdu with hdu | hdu <;> rcases hdv with hdv | hdv
  · obtain ⟨_, hu_eq⟩ := mem_darts_crossWalk _ _ _ hdu
    obtain ⟨_, hv_eq⟩ := mem_darts_crossWalk _ _ _ hdv
    have hu0 : cons3 (u 0) (tail3 (σ.symm (cons3 ((σ u) 0) (tail3 (σ u))))) = u := by
      rw [cons3_tail3, σ.symm_apply_apply, cons3_tail3]
    have hv0 : cons3 (v 0) (tail3 (σ.symm (cons3 ((σ v) 0) (tail3 (σ v))))) = v := by
      rw [cons3_tail3, σ.symm_apply_apply, cons3_tail3]
    exact huv (hu0.symm.trans (hu_eq.symm.trans (hv_eq.trans hv0)))
  · obtain ⟨hne, _⟩ := mem_darts_crossWalk _ _ _ hdu
    obtain ⟨h1, h2, _⟩ := mem_darts_liftWalk _ _ hdv
    exact hne (h1.trans h2.symm)
  · obtain ⟨h1, h2, _⟩ := mem_darts_liftWalk _ _ hdu
    obtain ⟨hne, _⟩ := mem_darts_crossWalk _ _ _ hdv
    exact hne (h1.trans h2.symm)
  · obtain ⟨hu1, _, du', hdu', hduf, hdus⟩ := mem_darts_liftWalk _ _ hdu
    obtain ⟨hv1, _, dv', hdv', hdvf, hdvs⟩ := mem_darts_liftWalk _ _ hdv
    have hc : (σ u) 0 = (σ v) 0 := hu1.symm.trans hv1
    have hy : tail3 (σ u) ≠ tail3 (σ v) := by
      intro heq
      apply huv
      apply σ.injective
      rw [← cons3_tail3 (σ u), ← cons3_tail3 (σ v), hc, heq]
    have hdeq : du' = dv' := by
      cases du' with
      | mk p1 a1 =>
        cases dv' with
        | mk p2 a2 =>
          congr 1
          exact Prod.ext (hduf.trans hdvf.symm) (hdus.trans hdvs.symm)
    rw [hc] at hdu'
    rw [hdeq] at hdu'
    exact hW ((σ v) 0) (tail3 (σ u)) (tail3 (σ v)) hy hdu' hdv'

private lemma main_proof : OMA.R_wp_szymanski_s_conjecture_R1.H1 := by
  intro n h1 h3 σ
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact routable_one σ
  · exact routable_two σ
  · exact routable_three σ

end OMA_Szymanski_H1

theorem OMA.solution : OMA.R_wp_szymanski_s_conjecture_R1.H1 :=
  OMA_Szymanski_H1.main_proof
