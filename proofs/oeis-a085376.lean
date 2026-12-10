import OMAStatements.S_oeis_a085376

namespace OMA.A085376Proof

open OMA.S_oeis_a085376

private def pair : ℕ → ℕ × ℕ
  | 0 => (1, 3)
  | m + 1 =>
      let (x, y) := pair m
      (4 * y - x, 11 * y - 3 * x)

private lemma q0 (m : ℕ) :
    let (x, y) := pair m
    1 ≤ x ∧ y ≤ 3 * x ∧ 3125 * x < 1147 * y := by
  induction m with
  | zero => simp [pair]
  | succ m ih =>
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at ih
    rcases ih with ⟨hx, hle, hlt⟩
    simp only [pair, hp]
    refine ⟨by omega, by omega, by omega⟩

private def seq (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 1 then (pair ((n - 1) / 2)).1
  else (pair ((n - 2) / 2)).2

private lemma q1 (m : ℕ) : seq (2 * m + 1) = (pair m).1 := by
  unfold seq
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  simp [h2]

private lemma q2 (m : ℕ) : seq (2 * m + 2) = (pair m).2 := by
  unfold seq
  simp

private lemma q3 (n : ℕ) (hn : 5 ≤ n) :
    (seq n : ℤ) = 10 * (seq (n - 2) : ℤ) - (seq (n - 4) : ℤ) := by
  rcases Nat.even_or_odd (n - 5) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn_eq : n = 2 * (m + 2) + 1 := by omega
    have hn2 : n - 2 = 2 * (m + 1) + 1 := by omega
    have hn4 : n - 4 = 2 * m + 1 := by omega
    rw [hn2, hn4, hn_eq, q1, q1, q1]
    have hinv0 := q0 m
    have hinv1 := q0 (m + 1)
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv0
    simp only [pair, hp] at hinv1 ⊢
    omega
  · have hn_eq : n = 2 * (m + 2) + 2 := by omega
    have hn2 : n - 2 = 2 * (m + 1) + 2 := by omega
    have hn4 : n - 4 = 2 * m + 2 := by omega
    rw [hn2, hn4, hn_eq, q2, q2, q2]
    have hinv0 := q0 m
    have hinv1 := q0 (m + 1)
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv0
    simp only [pair, hp] at hinv1 ⊢
    omega

private def q4 : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => 100000 * a < 36704 * b ∧ q4 (b :: rest)

private lemma q5 {p : List ℕ} {u v : ℕ}
    (hp : q4 (p ++ [u])) (huv : 100000 * u < 36704 * v) :
    q4 (p ++ [u, v]) := by
  induction p with
  | nil =>
    simpa [q4] using huv
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, q4] at hp ⊢
      exact ⟨hp.1, huv, trivial⟩
    | cons b rest' =>
      simp only [List.cons_append, q4] at hp ⊢
      exact ⟨hp.1, ih hp.2⟩

private lemma q6 (p : List ℕ) (u : ℕ) (tail : List ℕ)
    (hp : q4 (p ++ [u])) :
    rdisStep (p ++ u :: tail) = p ++ rdisStep (u :: tail) := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, q4] at hp
      simp only [List.cons_append, List.nil_append, rdisStep]
      have hnot : ¬ (36704 * u ≤ 100000 * a) := by omega
      simp [hnot]
    | cons b rest' =>
      simp only [List.cons_append, q4] at hp
      simp only [List.cons_append, rdisStep]
      have hnot : ¬ (36704 * b ≤ 100000 * a) := by omega
      simp only [hnot, ↓reduceIte]
      rw [← List.cons_append, ih hp.2]
      rfl

private lemma q7 (v : ℕ) (tail : List ℕ) :
    ∃ tail', rdisStep (v :: tail) = v :: tail' := by
  cases tail with
  | nil => exact ⟨[], rfl⟩
  | cons w rest =>
    by_cases h : 36704 * w ≤ 100000 * v
    · exact ⟨(v + w) :: rdisStep (w :: rest), by simp [rdisStep, h]⟩
    · exact ⟨rdisStep (w :: rest), by simp [rdisStep, h]⟩

private lemma q8 {p : List ℕ} {u v : ℕ} {tail : List ℕ}
    (hp : q4 (p ++ [u])) (hins : 36704 * v ≤ 100000 * u) :
    ∃ tail', rdisStep (p ++ u :: v :: tail) = p ++ u :: (u + v) :: v :: tail' := by
  rw [q6 p u (v :: tail) hp]
  simp only [rdisStep, hins, ↓reduceIte]
  rcases q7 v tail with ⟨tail', htail'⟩
  exact ⟨tail', by rw [htail']⟩

private lemma q9 {p : List ℕ} {u : ℕ}
    (hp : q4 (p ++ [u])) :
    ∀ k tail, ∃ tail', rdisStep^[k] (p ++ u :: tail) = p ++ u :: tail' := by
  intro k
  induction k with
  | zero => intro tail; exact ⟨tail, rfl⟩
  | succ k ih =>
    intro tail
    rw [Function.iterate_succ_apply']
    rcases ih tail with ⟨tail1, h1⟩
    rw [h1, q6 p u tail1 hp]
    rcases q7 u tail1 with ⟨tail2, h2⟩
    exact ⟨tail2, by rw [h2]⟩

private def qa : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => qa m ++ [(pair m).2, (pair (m + 1)).1]

private lemma qb (m : ℕ) : (qa m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [qa, ih]; omega

private lemma qc? (m i : ℕ) (hi : i < 2 * m + 1) :
    (qa m)[i]? = some (seq (i + 1)) := by
  induction m with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [qa, seq, pair]
  | succ m ih =>
    simp only [qa]
    by_cases hlt : i < 2 * m + 1
    · rw [List.getElem?_append_left (by rw [qb]; exact hlt)]
      exact ih hlt
    · rw [List.getElem?_append_right (by rw [qb]; omega)]
      rw [qb]
      have hcases : i = 2 * m + 1 ∨ i = 2 * m + 2 := by omega
      rcases hcases with rfl | rfl
      · simp [q2]
      · have hsub : 2 * m + 2 - (2 * m + 1) = 1 := by omega
        rw [hsub]
        have hidx : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
        rw [hidx, q1]
        rfl

private lemma qd (m : ℕ) :
    q4 (qa m ++ [(pair m).2]) ∧
    ∃ tail, rdisStage (5 * m + 2) =
      qa m ++ (pair m).2 :: ((pair m).2 - (pair m).1) :: tail := by
  induction m with
  | zero =>
    refine ⟨by simp [qa, pair, q4], ?_⟩
    refine ⟨[3, 1], ?_⟩
    decide
  | succ m ih =>
    rcases ih with ⟨hfroz, tail0, hst0⟩
    have hinv := q0 m
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv hfroz hst0
    rcases hinv with ⟨hx, hle, hlt⟩
    set x' : ℕ := 4 * y - x
    set y' : ℕ := 11 * y - 3 * x
    have hp1 : pair (m + 1) = (x', y') := by simp [pair, hp, x', y']

    have h1_cond : 36704 * (y - x) ≤ 100000 * y := by omega
    rcases q8 hfroz h1_cond with ⟨t1, ht1⟩
    have hs1 : rdisStage (5 * m + 3) =
        qa m ++ y :: (y + (y - x)) :: (y - x) :: t1 := by
      change rdisStep (rdisStage (5 * m + 2)) = _
      rw [hst0, ht1]

    have h2_cond : 36704 * (y + (y - x)) ≤ 100000 * y := by omega
    rcases q8 hfroz h2_cond with ⟨t2, ht2⟩
    have hs2 : rdisStage (5 * m + 4) =
        qa m ++ y :: (y + (y + (y - x))) :: (y + (y - x)) :: t2 := by
      change rdisStep (rdisStage (5 * m + 3)) = _
      rw [hs1, ht2]

    have h3_cond : 36704 * (y + (y + (y - x))) ≤ 100000 * y := by omega
    rcases q8 hfroz h3_cond with ⟨t3, ht3⟩
    have hx'_eq : y + (y + (y + (y - x))) = x' := by omega
    have hdiff1 : y + (y + (y - x)) = x' - y := by omega
    have hs3 : rdisStage (5 * m + 5) =
        (qa m ++ [y]) ++ x' :: (x' - y) :: t3 := by
      change rdisStep (rdisStage (5 * m + 4)) = _
      rw [hs2, ht3, hx'_eq, hdiff1, List.append_assoc]
      rfl

    have hfroz1 : q4 ((qa m ++ [y]) ++ [x']) := by
      rw [List.append_assoc]
      exact q5 hfroz (by omega)

    have h4_cond : 36704 * (x' - y) ≤ 100000 * x' := by omega
    rcases q8 hfroz1 h4_cond with ⟨t4, ht4⟩
    have hs4 : rdisStage (5 * m + 6) =
        (qa m ++ [y]) ++ x' :: (x' + (x' - y)) :: (x' - y) :: t4 := by
      change rdisStep (rdisStage (5 * m + 5)) = _
      rw [hs3, ht4]

    have h5_cond : 36704 * (x' + (x' - y)) ≤ 100000 * x' := by omega
    rcases q8 hfroz1 h5_cond with ⟨t5, ht5⟩
    have hy'_eq : x' + (x' + (x' - y)) = y' := by omega
    have hdiff2 : x' + (x' - y) = y' - x' := by omega
    have h5_idx : 5 * (m + 1) + 2 = 5 * m + 7 := by omega
    have hs5 : rdisStage (5 * (m + 1) + 2) =
        qa (m + 1) ++ y' :: (y' - x') :: t5 := by
      rw [h5_idx]
      change rdisStep (rdisStage (5 * m + 6)) = _
      rw [hs4, ht5, hy'_eq, hdiff2]
      simp only [qa, hp, hp1, List.append_assoc, List.cons_append, List.nil_append]

    have hfroz2 : q4 (qa (m + 1) ++ [y']) := by
      have hstep : 100000 * x' < 36704 * y' := by omega
      have h := q5 hfroz1 hstep
      simpa [qa, hp, hp1, List.append_assoc] using h
    rw [hp1]
    exact ⟨hfroz2, t5, hs5⟩

private lemma qe (a b : ℕ) : rdisStage (a + b) = rdisStep^[b] (rdisStage a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, Function.iterate_succ_apply']
    change rdisStep (rdisStage (a + b)) = rdisStep (rdisStep^[b] (rdisStage a))
    rw [ih]

private lemma qf (n : ℕ) (hn : 1 ≤ n) : IsRdisLimit n (seq n) := by
  set m := (n - 1) / 2
  refine ⟨5 * m + 2, ?_⟩
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [qe]
  rcases qd m with ⟨hfroz, tail0, hst0⟩
  rw [hst0]
  rcases q9 hfroz k (((pair m).2 - (pair m).1) :: tail0) with ⟨tail', htail'⟩
  rw [htail']
  have hlt : n - 1 < 2 * m + 2 := by omega
  by_cases hlt1 : n - 1 < 2 * m + 1
  · rw [List.getElem?_append_left (by rw [qb]; exact hlt1)]
    rw [qc? m (n - 1) hlt1, Nat.sub_add_cancel hn]
  · have heq : n - 1 = 2 * m + 1 := by omega
    rw [List.getElem?_append_right (by rw [qb]; omega)]
    rw [qb, heq, Nat.sub_self]
    have hn_eq : n = 2 * m + 2 := by omega
    rw [hn_eq, q2]
    rfl

private lemma qg {n v w : ℕ} (hv : IsRdisLimit n v) (hw : IsRdisLimit n w) :
    v = w := by
  rcases hv with ⟨T1, hT1⟩
  rcases hw with ⟨T2, hT2⟩
  have h1 := hT1 (max T1 T2) (le_max_left T1 T2)
  have h2 := hT2 (max T1 T2) (le_max_right T1 T2)
  rw [h1] at h2
  exact Option.some.inj h2

private lemma qh {n : ℕ} (hn : 1 ≤ n) : a085376 n = seq n := by
  have hex : ∃ v, IsRdisLimit n v := ⟨seq n, qf n hn⟩
  unfold a085376
  rw [dif_pos hex]
  exact qg (Classical.choose_spec hex) (qf n hn)

theorem main_proof :
    (∀ n ≥ 1, ∃ v, IsRdisLimit n v) ∧
    (∀ n ≥ 5, (a085376 n : ℤ) = 10 * (a085376 (n - 2) : ℤ) - (a085376 (n - 4) : ℤ)) := by
  refine ⟨fun n hn => ⟨seq n, qf n hn⟩, ?_⟩
  intro n hn
  rw [qh (by omega), qh (by omega), qh (by omega)]
  exact q3 n hn

end OMA.A085376Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a085376.main :=
  OMA.A085376Proof.main_proof
