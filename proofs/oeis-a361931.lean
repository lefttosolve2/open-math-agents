import OMAStatements.S_oeis_a361931

open OMA.S_oeis_a361931

namespace OMA.A361931Aux

noncomputable abbrev b := a361929

lemma prefix_form (n : ℕ) : reversedPrefix (n+1) = b (n+2) :: reversedPrefix n := by
  simp [a361929, reversedPrefix]

def candidates (l : List ℕ) : Set ℕ := {m | 1 < m ∧ ∀ q ∈ l, Nat.Coprime m q}

lemma inf_specs {l : List ℕ} (hl : ∀ q ∈ l, Nat.Prime q) :
    IsLeast (candidates l) (sInf (candidates l)) ∧ Nat.Prime (sInf (candidates l)) := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (l.toFinset.sup id + 1)
  have hN : (candidates l).Nonempty := by
    refine ⟨p, hp.one_lt, ?_⟩
    intro q hq
    have hqle : q ≤ l.toFinset.sup id := Finset.le_sup (f := id) (by simpa using hq)
    exact hp.coprime_iff_not_dvd.mpr fun hd => (not_le_of_gt (show q < p by omega))
      (Nat.le_of_dvd (hl q hq).pos hd)
  have hm : sInf (candidates l) ∈ candidates l := Nat.sInf_mem hN
  have hmin : ∀ m ∈ candidates l, sInf (candidates l) ≤ m := fun m h => Nat.sInf_le h
  refine ⟨⟨hm, hmin⟩, ?_⟩
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show sInf (candidates l) ≠ 1 from ne_of_gt hm.1)
  have he : r ∈ candidates l := ⟨hr.one_lt, fun q hq => (hm.2 q hq).coprime_dvd_left hd⟩
  rwa [le_antisymm (hmin r he) (Nat.le_of_dvd (by have := hm.1; omega) hd)]

lemma prefix_prime (n : ℕ) : ∀ q ∈ reversedPrefix n, Nat.Prime q := by
  induction n with
  | zero => simpa [reversedPrefix] using Nat.prime_two
  | succ n ih =>
    rw [reversedPrefix]
    intro q hq
    rcases List.mem_cons.mp hq with h | h
    · subst q
      exact (inf_specs (fun q hq => ih q (List.mem_of_mem_take hq))).2
    · exact ih q h

lemma prime_at {n : ℕ} (hn : 0 < n) : Nat.Prime (b n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact Nat.prime_two
    | succ n => exact prefix_prime (n+1) _ (by rw [prefix_form]; simp)

def seen (n w q : ℕ) : Prop := ∃ i, 0 < i ∧ i ≤ n ∧ n < i+w ∧ b i = q

lemma mem_prefix_take (n w q : ℕ) : q ∈ (reversedPrefix n).take w ↔ seen (n+1) w q := by
  unfold seen
  induction n generalizing w with
  | zero =>
    cases w with
    | zero => simp; omega
    | succ w =>
      simp only [reversedPrefix, List.take_succ_cons, List.take_nil, List.mem_singleton]
      constructor
      · intro h
        exact ⟨1, by omega, by omega, by omega, h.symm⟩
      · rintro ⟨i, hi, hi', _, he⟩
        obtain rfl : i = 1 := by omega
        exact he.symm
  | succ n ih =>
    cases w with
    | zero => simp; omega
    | succ w =>
      rw [prefix_form, List.take_succ_cons, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨i, hi, hi', hd, he⟩)
        · exact ⟨n+2, by omega, by omega, by omega, h.symm⟩
        · exact ⟨i, hi, by omega, by omega, he⟩
      · rintro ⟨i, hi, hi', hd, he⟩
        by_cases hh : i = n+2
        · exact Or.inl (hh ▸ he).symm
        · exact Or.inr ⟨i, hi, by omega, by omega, he⟩

lemma least_missing {n : ℕ} (hn : 0 < n) :
    IsLeast {q | Nat.Prime q ∧ ¬ seen n (n.gcd (b n)) q} (b (n+1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  let l := (reversedPrefix k).take ((k+1).gcd (b (k+1)))
  have hh : ∀ q, q ∈ l ↔ seen (k+1) ((k+1).gcd (b (k+1))) q := mem_prefix_take k _
  have hp : ∀ q ∈ l, Nat.Prime q := fun q hq => prefix_prime k q (List.mem_of_mem_take hq)
  have he : b (k+1+1) = sInf (candidates l) := by simp [a361929, reversedPrefix, candidates, l]
  rw [he]
  have hs := inf_specs hp
  have hc (q : ℕ) (hq : Nat.Prime q) : q ∈ candidates l ↔ q ∉ l := by
    constructor
    · intro h hm
      exact hq.coprime_iff_not_dvd.mp (h.2 q hm) dvd_rfl
    · intro h
      refine ⟨hq.one_lt, fun r hr => hq.coprime_iff_not_dvd.mpr fun hd => h ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hp r hr)).mp hd]
  exact ⟨⟨hs.2, fun h => (hc _ hs.2).mp hs.1.1 ((hh _).mpr h)⟩,
    fun q h => hs.1.2 ((hc q h.1).mpr fun hm => h.2 ((hh q).mp hm))⟩

lemma less_seen {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hl : q < b (n+1)) :
    seen n (n.gcd (b n)) q := by
  by_contra h
  exact (not_le_of_gt hl) ((least_missing hn).2 (show q.Prime ∧ _ from ⟨hq, h⟩))

lemma now_seen {n : ℕ} (hn : 0 < n) : seen n (n.gcd (b n)) (b n) :=
  ⟨n, hn, le_rfl, Nat.lt_add_of_pos_right (Nat.gcd_pos_of_pos_left _ hn), rfl⟩

lemma adjacent {n : ℕ} (hn : 0 < n) : b (n+1) ≠ b n := by
  intro h
  exact (least_missing hn).1.2 (h ▸ now_seen hn)

lemma gcd_if_dvd {n q : ℕ} (hq : q.Prime) (h : ¬ q ∣ n) : n.gcd q = 1 := by
  rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right n q) with H | H
  · exact H
  · exact False.elim (h (H ▸ Nat.gcd_dvd_left n q))

lemma max_inactive {P n : ℕ} (hP : 2 < P) (hB : ∀ i, 0 < i → b i ≤ P)
    (hn : 0 < n) (he : b n = P) : ¬ P ∣ n := by
  intro hd
  have hn1 : 1 < n := by
    by_contra! h
    obtain rfl : n = 1 := by omega
    change 2 = P at he
    omega
  obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
  have ht : 0 < t := by omega
  have hlt : b t < P := lt_of_le_of_ne (hB t ht) (fun e => adjacent ht (he.trans e.symm))
  have hg : (t+1).gcd (b (t+1)) = P := by rw [he, Nat.gcd_eq_right hd]
  have hl := least_missing (show 0 < t+1 by omega)
  have hp := hl.1.1
  have hb := hB (t+1+1) (by omega)
  apply hl.1.2
  by_cases h : b (t+1+1) = P
  · rw [h, ← he]
    exact now_seen (by omega)
  · obtain ⟨i, hi, hil, hir, hie⟩ := less_seen ht hp (show b (t+1+1) < b (t+1) by omega)
    have hw := Nat.gcd_le_right t (prime_at ht).pos
    exact ⟨i, hi, by omega, by omega, hie⟩

def step (l : List ℕ) : ℕ :=
  if !l.contains 2 then 2 else if !l.contains 3 then 3 else if !l.contains 5 then 5 else
  if !l.contains 7 then 7 else if !l.contains 11 then 11 else if !l.contains 13 then 13 else
  if !l.contains 17 then 17 else 0

def trace (s : ℕ) : ℕ → List ℕ
  | 0 => [s]
  | n+1 => let l := trace s n; step (l.take ((n+1).gcd (l.headD 0))) :: l

lemma small_prime {q : ℕ} (h : q.Prime) (hq : q ≤ 17) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
  have := h.two_le
  interval_cases q <;> norm_num at *

lemma step_least {l : List ℕ} (h : step l ≠ 0) :
    IsLeast {q | q.Prime ∧ q ∉ l} (step l) := by
  unfold step at h ⊢
  split_ifs at h ⊢ <;> try contradiction
  all_goals
    simp_all
    refine ⟨⟨by norm_num, by assumption⟩, ?_⟩
    intro q hq
    by_contra! hh
    rcases small_prime hq.1 (by omega) with h' | h' | h' | h' | h' | h' | h' <;>
      subst q <;> first | omega | exact hq.2 (by assumption)

lemma head_take (l : List ℕ) (k : ℕ) : (l.take (k+1)).headD 0 = l.headD 0 := by
  cases l <;> rfl

lemma trace_correct {N s K : ℕ} (hstart : b (N+1) = s)
    (hshift : ∀ i q, q ∈ trace s K → (N+i).gcd q = i.gcd q) (hne : 0 ∉ trace s K) :
    trace s K = (reversedPrefix (N+K)).take (K+1) := by
  induction K with
  | zero =>
    simp only [Nat.add_zero, trace]
    rw [← hstart]
    cases N <;> simp [a361929, reversedPrefix]
  | succ k ih =>
    have htail : ∀ q ∈ trace s k, q ∈ trace s (k+1) := fun q hq => by
      rw [trace]; exact List.mem_cons_of_mem _ hq
    have he := ih (fun i q hq => hshift i q (htail q hq)) (fun h => hne (htail 0 h))
    let w := (k+1).gcd ((trace s k).headD 0)
    have hh : (trace s k).headD 0 = b (N+k+1) := by rw [he, head_take]; rfl
    have hm : b (N+k+1) ∈ trace s k := by
      rw [he, mem_prefix_take]
      exact ⟨N+k+1, by omega, le_rfl, by omega, rfl⟩
    have hw : (N+k+1).gcd (b (N+k+1)) = w := by
      change (N+(k+1)).gcd (b (N+k+1)) = w
      rw [hshift (k+1) _ (htail _ hm), ← hh]
    have ht : (trace s k).take w = (reversedPrefix (N+k)).take w := by
      rw [he, List.take_take, min_eq_left (Nat.gcd_le_left _ (by omega))]
    have hz : step ((trace s k).take w) ≠ 0 := by
      intro h
      apply hne
      rw [trace]
      exact List.mem_cons.mpr (Or.inl h.symm)
    have hs := step_least hz
    rw [ht] at hs
    have hset : {q | Nat.Prime q ∧ q ∉ (reversedPrefix (N+k)).take w} =
        {q | Nat.Prime q ∧ ¬ seen (N+k+1) ((N+k+1).gcd (b (N+k+1))) q} := by
      simp only [hw, mem_prefix_take]
    rw [hset] at hs
    have hstep := hs.unique (least_missing (show 0 < N+k+1 by omega))
    rw [← ht] at hstep
    rw [trace, show N+(k+1) = N+k+1 by omega, prefix_form, List.take_succ_cons, ← he]
    exact congrArg (fun x => x :: trace s k) hstep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma trace_large : (trace 2 507).headD 0 = 17 ∧ 0 ∉ trace 2 507 := by
  have h : ((trace 2 507).headD 0 == 17 && !(trace 2 507).contains 0) = true := by decide +kernel
  simpa using h

lemma at_508 : b 508 = 17 := by
  have he := trace_correct (N := 0) (s := 2) (K := 507) rfl (by simp) trace_large.2
  have h := trace_large.1
  rw [he, head_take] at h
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma trace_small : ∀ s : Fin 8, s.val = 3 ∨ s.val = 5 ∨ s.val = 7 →
    (trace s.val 39).take 22 = (trace 2 39).take 22 ∧
    (trace s.val 39).all (fun q => q != 0 && q <= 13) = true := by decide +kernel

set_option maxRecDepth 10000 in
lemma trace_small_base : 0 ∉ trace 2 39 ∧ (trace 2 39).drop 22 ⊆ (trace 2 39).take 22 := by
  constructor
  · have h : (!(trace 2 39).contains 0) = true := by decide +kernel
    simpa using h
  · have h : ((trace 2 39).drop 22).all (fun q => ((trace 2 39).take 22).contains q) = true := by decide +kernel
    intro q hq
    have hx := List.all_eq_true.mp h q hq
    simpa using hx

lemma single_window {n q : ℕ} : seen n 1 q ↔ 0 < n ∧ b n = q := by
  constructor
  · rintro ⟨i, hi, hil, hir, he⟩
    obtain rfl : i = n := by omega
    exact ⟨hi, he⟩
  · rintro ⟨hn, he⟩
    exact ⟨n, hn, le_rfl, by omega, he⟩

lemma one_step {n : ℕ} (hn : 0 < n) (h : n.gcd (b n) = 1) :
    b (n+1) = if b n = 2 then 3 else 2 := by
  have hl := least_missing hn
  rw [h] at hl
  by_cases he : b n = 2
  · rw [if_pos he]
    have hu := hl.2 (show Nat.Prime 3 ∧ ¬ seen n 1 3 from ⟨by norm_num, by simp [single_window, he]⟩)
    have hv := hl.1.2
    simp only [single_window, hn, true_and, he] at hv
    have hh := hl.1.1.two_le
    omega
  · rw [if_neg he]
    have hu := hl.2 (show Nat.Prime 2 ∧ ¬ seen n 1 2 from ⟨by norm_num, by simp [single_window, he]⟩)
    have hh := hl.1.1.two_le
    omega

lemma seen_two {n q : ℕ} (hn : 1 < n) : seen n 2 q ↔ b n = q ∨ b (n-1) = q := by
  constructor
  · rintro ⟨i, hp, hl, hh, he⟩
    obtain rfl | rfl : i = n ∨ i = n-1 := by omega
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨n, by omega, le_rfl, by omega, h⟩
    · exact ⟨n-1, by omega, by omega, by omega, h⟩

lemma seen_three {n q : ℕ} (hn : 2 < n) : seen n 3 q ↔ b n = q ∨ b (n-1) = q ∨ b (n-2) = q := by
  constructor
  · rintro ⟨i, hp, hl, hh, he⟩
    obtain rfl | rfl | rfl : i = n ∨ i = n-1 ∨ i = n-2 := by omega
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · rintro (h | h | h)
    · exact ⟨n, by omega, le_rfl, by omega, h⟩
    · exact ⟨n-1, by omega, by omega, by omega, h⟩
    · exact ⟨n-2, by omega, by omega, by omega, h⟩

lemma seed {N P : ℕ} (hN : 2 < N) (hP : 17 ≤ P)
    (hB : ∀ i, 0 < i → b i ≤ P) (hM : ∀ q, 0 < q → q < P → q ∣ N) :
    b (N+1) = 3 ∨ b (N+1) = 5 ∨ b (N+1) = 7 := by
  have hpos : 0 < N-1 := by omega
  have hp := prime_at hpos
  have hd : ¬ b (N-1) ∣ N-1 := by
    by_cases he : b (N-1) = P
    · rw [he]
      exact max_inactive (by omega) hB hpos he
    · intro hd
      have hx := Nat.dvd_sub (hM _ hp.pos (lt_of_le_of_ne (hB _ hpos) he)) hd
      have h1 : N - (N-1) = 1 := by omega
      rw [h1] at hx
      exact hp.not_dvd_one hx
  have hn := one_step hpos (gcd_if_dvd hp hd)
  rw [show N-1+1 = N by omega] at hn
  have hl := least_missing (show 0 < N by omega)
  have hprime := hl.1.1
  have h2 := hprime.two_le
  by_cases he : b (N-1) = 2
  · rw [if_pos he] at hn
    rw [hn, Nat.gcd_eq_right (hM 3 (by omega) (by omega))] at hl
    have hnot := hl.1.2
    rw [seen_three hN, hn, he] at hnot
    have hbound : b (N+1) ≤ 7 := by
      by_cases hx : b (N-2) = 5
      · exact hl.2 (show Nat.Prime 7 ∧ ¬ seen N 3 7 from ⟨by norm_num, by simp [seen_three hN, hn, he, hx]⟩)
      · exact (hl.2 (show Nat.Prime 5 ∧ ¬ seen N 3 5 from ⟨by norm_num, by simp [seen_three hN, hn, he, hx]⟩)).trans (by omega)
    generalize b (N+1) = q at h2 hbound hprime hnot ⊢
    interval_cases q <;> norm_num at *
  · rw [if_neg he] at hn
    rw [hn, Nat.gcd_eq_right (hM 2 (by omega) (by omega))] at hl
    have hnot := hl.1.2
    rw [seen_two (by omega), hn] at hnot
    have hbound : b (N+1) ≤ 5 := by
      by_cases hx : b (N-1) = 3
      · exact hl.2 (show Nat.Prime 5 ∧ ¬ seen N 2 5 from ⟨by norm_num, by simp [seen_two (show 1 < N by omega), hn, hx]⟩)
      · exact (hl.2 (show Nat.Prime 3 ∧ ¬ seen N 2 3 from ⟨by norm_num, by simp [seen_two (show 1 < N by omega), hn, hx]⟩)).trans (by omega)
    generalize b (N+1) = q at h2 hbound hprime hnot ⊢
    interval_cases q <;> norm_num at *

lemma shifted_seen {N i w q : ℕ} (hw : w ≤ i) :
    seen (N+i) w q ↔ ∃ j, 0 < j ∧ j ≤ i ∧ i < j+w ∧ b (N+j) = q := by
  constructor
  · rintro ⟨j, hp, hl, hh, he⟩
    exact ⟨j-N, by omega, by omega, by omega, by rwa [show N+(j-N) = j by omega]⟩
  · rintro ⟨j, hp, hl, hh, he⟩
    exact ⟨N+j, by omega, by omega, by omega, he⟩

lemma extend_copy {N P i : ℕ} (hP : 17 ≤ P) (hi : 40 ≤ i)
    (hB : ∀ j, 0 < j → b j ≤ P) (hM : ∀ q, 0 < q → q < P → q ∣ N)
    (hearly : ∀ j, 0 < j → j < 19 → b (N+j) ≤ 13)
    (hcovered : ∀ q, seen 40 40 q → seen 40 22 q)
    (hagree : ∀ j, 19 ≤ j → j ≤ i → b (N+j) = b j) :
    b (N+(i+1)) = b (i+1) := by
  have hpos : 0 < i := by omega
  have hpos' : 0 < N+i := by omega
  have he := hagree i (by omega) le_rfl
  let w := i.gcd (b i)
  have hg : (N+i).gcd (b (N+i)) = w := by
    rw [he]
    by_cases h : b i = P
    · have ha : ¬ b i ∣ i := by rw [h]; exact max_inactive (by omega) hB hpos h
      have ha' : ¬ b i ∣ N+i := by rw [h]; exact max_inactive (by omega) hB hpos' (he.trans h)
      exact (gcd_if_dvd (prime_at hpos) ha').trans (gcd_if_dvd (prime_at hpos) ha).symm
    · have hd := hM _ (prime_at hpos).pos (lt_of_le_of_ne (hB _ hpos) h)
      simpa only [Nat.zero_add] using ((Nat.modEq_zero_iff_dvd.mpr hd).add_right i).gcd_eq
  have hw : w ≤ i := Nat.gcd_le_left _ hpos
  have hw' : w ≠ i → w+w ≤ i := by
    intro h
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_left i (b i)
    change i = w*d at hd
    have hd2 : 2 ≤ d := by
      by_contra! hh
      interval_cases d
      · simp only [Nat.mul_zero] at hd
        omega
      · simp only [Nat.mul_one] at hd
        exact h hd.symm
    have hh := Nat.mul_le_mul_left w hd2
    omega
  have hnear (j : ℕ) (hj : i < j+w) (hj' : j < 19) : w = i := by
    by_contra h
    have := hw' h
    omega
  have hseen (q : ℕ) (hq : Nat.Prime q) : seen (N+i) w q ↔ seen i w q := by
    rw [shifted_seen hw]
    constructor
    · rintro ⟨j, hj, hjl, hjr, hje⟩
      by_cases h : 19 ≤ j
      · exact ⟨j, hj, hjl, hjr, (hagree j h hjl).symm.trans hje⟩
      · have hw0 := hnear j hjr (by omega)
        have hle : w ≤ b i := Nat.gcd_le_right _ (prime_at hpos).pos
        have hqle := hearly j hj (by omega)
        have hlt : q < b i := by omega
        have hh := less_seen (n := i-1) (by omega) hq (by rwa [show i-1+1 = i by omega])
        obtain ⟨l, hl, hll, _, heq⟩ := hh
        exact ⟨l, hl, by omega, by omega, heq⟩
    · rintro ⟨j, hj, hjl, hjr, hje⟩
      by_cases h : 19 ≤ j
      · exact ⟨j, hj, hjl, hjr, (hagree j h hjl).trans hje⟩
      · have hw0 := hnear j hjr (by omega)
        obtain ⟨l, hl, hll, hlr, heq⟩ := hcovered q ⟨j, hj, by omega, by omega, hje⟩
        exact ⟨l, hl, by omega, by omega, (hagree l (by omega) (by omega)).trans heq⟩
  have H := least_missing hpos'
  rw [hg] at H
  have H' := least_missing hpos
  have hs : {q | q.Prime ∧ ¬ seen (N+i) w q} = {q | q.Prime ∧ ¬ seen i w q} := by
    ext q
    by_cases he : q.Prime
    · simp [he, hseen q he]
    · simp [he]
  rw [hs] at H
  rw [← Nat.add_assoc]
  exact H.unique H'

lemma shift_exists {P i : ℕ} (hp : P.Prime) :
    ∃ N, 2 < N ∧ (∀ q, 0 < q → q < P → q ∣ N) ∧ P ∣ N+i := by
  let L := (P-1).factorial
  have hc : P.Coprime L := hp.coprime_factorial_of_lt (by have := hp.pos; omega)
  obtain ⟨u, hu, huL⟩ := Nat.chineseRemainder hc (P - i % P) 0
  have hi : i ≡ i%P [MOD P] := (Nat.mod_mod _ _).symm
  have hh := hu.add hi
  rw [show P-i%P+i%P=P by have := Nat.mod_lt i hp.pos; omega] at hh
  have hud : P ∣ u+i := Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hL : 0 < P*L := Nat.mul_pos hp.pos (Nat.factorial_pos _)
  refine ⟨u + P*L*3, by omega, ?_, ?_⟩
  · intro q hq hl
    have hqd : q ∣ L := Nat.dvd_factorial hq (by omega)
    refine hqd.trans (Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp huL) ?_)
    exact (dvd_mul_left L P).trans (dvd_mul_right _ 3)
  · rw [show u + P*L*3+i = (u+i)+P*L*3 by omega]
    exact Nat.dvd_add hud ((dvd_mul_right P L).trans (dvd_mul_right _ 3))

lemma prefix_get (n j : ℕ) (hj : j ≤ n) : (reversedPrefix n)[j]? = some (b (n+1-j)) := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    rw [prefix_form]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getElem?_cons_succ]
      rw [ih j (by omega), show n+1-j = n+1+1-(j+1) by omega]

lemma compare_get {N : ℕ} (he : (reversedPrefix (N+39)).take 22 = (reversedPrefix 39).take 22)
    (j : ℕ) (hj : 19 ≤ j) (hj' : j ≤ 40) : b (N+j) = b j := by
  have ha := congrArg (fun l : List ℕ => l[40-j]?) he
  simp only [List.getElem?_take_of_lt (show 40-j < 22 by omega)] at ha
  rw [prefix_get _ _ (by omega), prefix_get _ _ (by omega),
      show N+39+1-(40-j) = N+j by omega, show 39+1-(40-j) = j by omega] at ha
  exact Option.some.inj ha

lemma trace_seen {N s w q : ℕ} (he : trace s 39 = (reversedPrefix (N+39)).take 40) (hw : w ≤ 40) :
    q ∈ (trace s 39).take w ↔ seen (N+40) w q := by
  rw [he, List.take_take, min_eq_left hw, mem_prefix_take]

lemma canon_trace : trace 2 39 = (reversedPrefix 39).take 40 :=
  trace_correct (N := 0) rfl (by simp) trace_small_base.1

lemma early_covered (q : ℕ) (h : seen 40 40 q) : seen 40 22 q := by
  have hm := (trace_seen (N := 0) canon_trace (w := 40) (q := q) le_rfl).2 h
  have hm' : q ∈ (trace 2 39).take 22 ++ (trace 2 39).drop 22 := by
    rw [List.take_append_drop]
    exact List.mem_of_mem_take hm
  rcases List.mem_append.mp hm' with he | he
  · exact (trace_seen (N := 0) canon_trace (by omega)).1 he
  · exact (trace_seen (N := 0) canon_trace (by omega)).1 (trace_small_base.2 he)

lemma start_copy {N P : ℕ} (hN : 2 < N) (hP : 17 ≤ P)
    (hB : ∀ j, 0 < j → b j ≤ P) (hM : ∀ q, 0 < q → q < P → q ∣ N) :
    (∀ j, 19 ≤ j → j ≤ 40 → b (N+j) = b j) ∧
    (∀ j, 0 < j → j < 19 → b (N+j) ≤ 13) := by
  have hs := seed hN hP hB hM
  let s : Fin 8 := ⟨b (N+1), by omega⟩
  obtain ⟨htagree, hval⟩ := trace_small s hs
  have hv (q : ℕ) (hq : q ∈ trace s.val 39) : q ≠ 0 ∧ q ≤ 13 := by
    simpa using List.all_eq_true.mp hval q hq
  have ht : trace s.val 39 = (reversedPrefix (N+39)).take 40 := by
    apply trace_correct rfl
    · intro i q hq
      have hh := hv q hq
      have hd := hM q (by omega) (by omega)
      simpa only [Nat.zero_add] using ((Nat.modEq_zero_iff_dvd.mpr hd).add_right i).gcd_eq
    · intro h
      exact (hv 0 h).1 rfl
  rw [ht, canon_trace] at htagree
  have he : (reversedPrefix (N+39)).take 22 = (reversedPrefix 39).take 22 := by
    simpa only [List.take_take, show min 22 40 = 22 by decide] using htagree
  refine ⟨compare_get he, ?_⟩
  intro j hj hj'
  have hh : seen (N+40) 40 (b (N+j)) := ⟨N+j, by omega, by omega, by omega, rfl⟩
  exact (hv _ (List.mem_of_mem_take ((trace_seen ht le_rfl).2 hh))).2

lemma copy_all {N P : ℕ} (hN : 2 < N) (hP : 17 ≤ P)
    (hB : ∀ j, 0 < j → b j ≤ P) (hM : ∀ q, 0 < q → q < P → q ∣ N) :
    ∀ j, 19 ≤ j → b (N+j) = b j := by
  obtain ⟨ha, hb⟩ := start_copy hN hP hB hM
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases he : j ≤ 40
    · exact ha j hj he
    · obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
      exact extend_copy hP (by omega) hB hM hb early_covered (fun k hk hk' => ih k (by omega) hk)

lemma no_max {P i : ℕ} (hi : 0 < i) (he : b i = P) (hB : ∀ j, 0 < j → b j ≤ P) : False := by
  have hP : 17 ≤ P := at_508 ▸ hB 508 (by omega)
  have hp : P.Prime := he ▸ prime_at hi
  obtain ⟨j, hj, hje⟩ : ∃ j, 19 ≤ j ∧ b j = P := by
    by_cases h : 19 ≤ i
    · exact ⟨i, h, he⟩
    · obtain ⟨k, hk, hkl, hkr, hke⟩ := early_covered P ⟨i, hi, by omega, by omega, he⟩
      exact ⟨k, by omega, hke⟩
  obtain ⟨N, hN, hM, hD⟩ := shift_exists (i := j) hp
  have hc := (copy_all hN hP hB hM j hj).trans hje
  exact max_inactive (by omega) hB (by omega) hc hD

end OMA.A361931Aux

open OMA.A361931Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a361931.main := by
  classical
  intro p hp
  by_contra hm
  have hb (j : ℕ) (hj : 0 < j) : b j < p := by
    have hl : b j ≤ p := by
      by_cases h : j = 1
      · subst j
        exact hp.two_le
      · obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
        exact (least_missing (show 0 < k by omega)).2
          (show Nat.Prime p ∧ ¬ seen k (k.gcd (b k)) p from
            ⟨hp, fun ⟨i, hi, _, _, he⟩ => hm ⟨i, hi, he⟩⟩)
    exact lt_of_le_of_ne hl (fun h => hm ⟨j, hj, h⟩)
  let S := (Finset.range p).filter (fun q => ∃ j, 0 < j ∧ b j = q)
  have hS (j : ℕ) (hj : 0 < j) : b j ∈ S := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb j hj), ⟨j, hj, rfl⟩⟩
  have hne : S.Nonempty := ⟨b 1, hS 1 (by omega)⟩
  obtain ⟨i, hi, he⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  exact no_max hi he (fun j hj => Finset.le_max' S (b j) (hS j hj))