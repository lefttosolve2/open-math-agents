import OMAReductions.R_oeis_a357377_R2

-- Reduction oeis-a357377.R2.H2.R1 of step oeis-a357377.R2.H2
-- Credit: @para1lel
-- Replay the greedy search through index 512 with bitsets for prior terms
-- and decimal substrings. The two remaining cases concern the sign of
-- the difference between the index and the previous term.

namespace OMA.R_oeis_a357377_R2_H2_R1

open OMA.S_oeis_a357377

private def wordKey (digits : List ℕ) : ℕ := Nat.ofDigits 11 (digits.map (· + 1))

private theorem decode_wordKey (digits : List ℕ) (h : ∀ d ∈ digits, d < 10) :
    Nat.digits 11 (wordKey digits) = digits.map (· + 1) := by
  apply Nat.digits_ofDigits 11 (by decide)
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    exact Nat.succ_lt_succ (h k hk)
  · intro hn
    obtain ⟨k, _, hk⟩ := List.mem_map.mp (List.getLast_mem hn)
    omega

private theorem wordKey_injective {a b : List ℕ} (ha : ∀ d ∈ a, d < 10)
    (hb : ∀ d ∈ b, d < 10) (h : wordKey a = wordKey b) : a = b := by
  have he := congrArg (Nat.digits 11) h
  rw [decode_wordKey a ha, decode_wordKey b hb] at he
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Nat.pred) he

private def insertBit (bits idx : ℕ) : ℕ := bits ||| (1 <<< idx)

private theorem insertBit_spec (bits idx k : ℕ) :
    (insertBit bits idx).testBit k = true ↔ bits.testBit k = true ∨ idx = k := by
  simp [insertBit, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private def insertWords (bits : ℕ) (ws : List (List ℕ)) : ℕ :=
  ws.foldl (fun acc w => insertBit acc (wordKey w)) bits

private theorem insertWords_spec (bits : ℕ) (ws : List (List ℕ)) (k : ℕ) :
    (insertWords bits ws).testBit k = true ↔ bits.testBit k = true ∨ ∃ w ∈ ws, wordKey w = k := by
  induction ws generalizing bits with
  | nil => simp [insertWords]
  | cons w ws ih =>
    change (insertWords (insertBit bits (wordKey w)) ws).testBit k = true ↔ _
    rw [ih, insertBit_spec]
    simp [or_assoc]

private theorem prefix_take_four (w rs : List ℕ) :
    w <+: rs.take 4 ↔ w.length ≤ 4 ∧ w <+: rs := by
  constructor
  · intro h
    have hlen := h.length_le
    rw [List.length_take] at hlen
    exact ⟨le_trans hlen (Nat.min_le_left _ _), h.trans (List.take_prefix 4 rs)⟩
  · rintro ⟨hlen, hp⟩
    rw [List.prefix_iff_eq_take, List.take_take, Nat.min_eq_left hlen]
    exact List.prefix_iff_eq_take.mp hp

private structure Window where
  tail : List ℕ
  bits : ℕ

private def Window.Valid (s : Window) (rs : List ℕ) : Prop :=
  s.tail = rs.take 4 ∧
    ∀ k, s.bits.testBit k = true ↔ ∃ w : List ℕ, w.length ≤ 4 ∧ w <:+: rs ∧ wordKey w = k

private def emptyWindow : Window := ⟨[], 1⟩

private theorem emptyWindow_valid : emptyWindow.Valid [] := by
  constructor
  · rfl
  · intro k
    have hb : Nat.testBit 1 k = decide (0 = k) := Nat.testBit_two_pow (n := 0)
    simp [emptyWindow, wordKey, hb]

private def Window.push (s : Window) (d : ℕ) : Window :=
  let tail := (d :: s.tail).take 4
  ⟨tail, insertWords s.bits tail.inits⟩

private theorem Window.push_valid {s : Window} {rs : List ℕ} (h : s.Valid rs) (d : ℕ) :
    (s.push d).Valid (d :: rs) := by
  have ht : (d :: s.tail).take 4 = (d :: rs).take 4 := by
    rw [h.1]
    simp [List.take_take]
  refine ⟨ht, ?_⟩
  intro k
  change (insertWords s.bits ((d :: s.tail).take 4).inits).testBit k = true ↔ _
  rw [insertWords_spec, ht, h.2 k]
  simp only [List.mem_inits, prefix_take_four, List.infix_cons_iff]
  aesop

private theorem Window.pushDigits_valid {s : Window} {rs : List ℕ}
    (h : s.Valid rs) (ds : List ℕ) : (ds.foldl Window.push s).Valid (ds.reverse ++ rs) := by
  induction ds generalizing s rs with
  | nil => simpa using h
  | cons d ds ih => simpa [List.reverse_cons, List.append_assoc] using ih (s.push_valid h d)

private theorem dstr_digits (n d : ℕ) (hd : d ∈ dstr n) : d < 10 := by
  by_cases hn : n = 0
  · simp [dstr, hn] at hd
    omega
  · rw [dstr, if_neg hn, List.mem_reverse] at hd
    exact Nat.digits_lt_base (by decide) hd

private theorem dstr_length (n : ℕ) (hn : n < 10000) : (dstr n).length ≤ 4 := by
  by_cases hz : n = 0
  · simp [dstr, hz]
  · have h := Nat.le_length_digits_le 10 n 9999 (by omega)
    simpa [dstr, hz, show (Nat.digits 10 9999).length = 4 by decide] using h

private def historyDigits (l : List ℕ) : List ℕ := l.reverse.flatMap dstr

private theorem digits_in_history {l : List ℕ} {d : ℕ} (h : d ∈ (historyDigits l).reverse) : d < 10 := by
  rcases List.mem_flatMap.mp (List.mem_reverse.mp h) with ⟨n, _, hn⟩
  exact dstr_digits n d hn

private theorem Window.sees_iff {s : Window} {l : List ℕ} (h : s.Valid (historyDigits l).reverse)
    {n : ℕ} (hn : n < 10000) :
    s.bits.testBit (wordKey (dstr n).reverse) = true ↔ dstr n <:+: historyDigits l := by
  rw [h.2]
  constructor
  · rintro ⟨w, _, hw, hk⟩
    have e := wordKey_injective (fun _ hd => digits_in_history (hw.sublist.subset hd))
      (fun d hd => dstr_digits n d (List.mem_reverse.mp hd)) hk
    exact List.reverse_infix.mp (e ▸ hw)
  · intro hsub
    exact ⟨(dstr n).reverse, by simpa using dstr_length n hn, List.reverse_infix.mpr hsub, rfl⟩

private structure Replay where
  previous : ℕ
  used : ℕ
  seen : Window

private def Replay.Valid (s : Replay) (l : List ℕ) : Prop :=
  s.previous = l.headD 0 ∧ s.previous < 10000 ∧
  (∀ k, s.used.testBit k = true ↔ k ∈ l) ∧ s.seen.Valid (historyDigits l).reverse

private def Replay.push (s : Replay) (n : ℕ) : Replay :=
  ⟨n, insertBit s.used n, (dstr n).foldl Window.push s.seen⟩

private theorem Replay.push_valid {s : Replay} {l : List ℕ} (h : s.Valid l)
    {n : ℕ} (hn : n < 10000) : (s.push n).Valid (n :: l) := by
  refine ⟨rfl, hn, ?_, ?_⟩
  · intro k
    change (insertBit s.used n).testBit k = true ↔ _
    rw [insertBit_spec, h.2.2.1 k, List.mem_cons]
    aesop
  · simpa [Replay.push, historyDigits, List.reverse_cons, List.flatMap_append] using
      Window.pushDigits_valid h.2.2.2 (dstr n)

private def start : Replay := (⟨0, 0, emptyWindow⟩ : Replay).push 0

private theorem start_valid : start.Valid (terms 0) := by
  apply Replay.push_valid _ (by decide)
  refine ⟨rfl, by decide, ?_, emptyWindow_valid⟩
  simp

private def absDiff (m n : ℕ) : ℕ := m - n + (n - m)

private theorem absDiff_eq (m n : ℕ) : absDiff m n = Int.natAbs ((m : ℤ) - (n : ℤ)) := by
  rcases le_total m n with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    simp [absDiff, Nat.sub_eq_zero_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    simp [absDiff, Nat.sub_eq_zero_of_le h]

private def Replay.accepts (s : Replay) (m : ℕ) : Bool :=
  !(s.used.testBit m) && !(s.seen.bits.testBit (wordKey (dstr (absDiff m s.previous)).reverse))

private theorem Replay.accepts_iff {s : Replay} {l : List ℕ} (h : s.Valid l)
    {m : ℕ} (hm : m < 10000) : s.accepts m = true ↔
    m ∉ l ∧ ¬ dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ))) <:+: historyDigits l := by
  have hp := h.2.1
  have hdiff : absDiff m s.previous < 10000 := by unfold absDiff; omega
  simp only [Replay.accepts, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [h.2.2.1 m, Window.sees_iff h.2.2.2 hdiff, absDiff_eq, h.1]

private def search (ok : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, lo => if ok lo then some lo else search ok fuel (lo + 1)

private theorem search_spec {ok : ℕ → Bool} {fuel lo m : ℕ} (h : search ok fuel lo = some m) :
    lo ≤ m ∧ m < lo + fuel ∧ ok m = true ∧ ∀ k, lo ≤ k → k < m → ok k = false := by
  induction fuel generalizing lo with
  | zero => simp [search] at h
  | succ fuel ih =>
    by_cases hlo : ok lo = true
    · have e : lo = m := by simpa [search, hlo] using h
      subst m
      exact ⟨le_rfl, by omega, hlo, fun k hk hkm => (by omega : False).elim⟩
    · have he : search ok fuel (lo + 1) = some m := by simpa [search, hlo] using h
      obtain ⟨hl, hu, hm, hmin⟩ := ih he
      refine ⟨by omega, by omega, hm, fun k hk hkm => ?_⟩
      by_cases e : k = lo
      · simpa [e] using Bool.eq_false_iff.mpr hlo
      · exact hmin k (by omega) hkm

private def Replay.find (s : Replay) : Option ℕ := search s.accepts 9999 1

private theorem Replay.find_spec {s : Replay} {l : List ℕ} (hl : s.Valid l)
    {m : ℕ} (h : s.find = some m) : next l = m ∧ m < 10000 := by
  obtain ⟨hmpos, hmb, ht, least⟩ := search_spec h
  have hgood := (s.accepts_iff hl hmb).mp ht
  have hmem : m ∈ {j | 0 < j ∧ j ∉ l ∧
      ¬ dstr (Int.natAbs ((j : ℤ) - (l.headD 0 : ℤ))) <:+: historyDigits l} :=
    ⟨hmpos, hgood⟩
  refine ⟨le_antisymm (Nat.sInf_le hmem) ?_, hmb⟩
  by_contra! hlt
  have he : next l ∈ {j | 0 < j ∧ j ∉ l ∧
      ¬ dstr (Int.natAbs ((j : ℤ) - (l.headD 0 : ℤ))) <:+: historyDigits l} :=
    Nat.sInf_mem ⟨m, hmem⟩
  have hp : 0 < next l := he.1
  have htrue := (s.accepts_iff hl (by omega : next l < 10000)).mpr he.2
  rw [least (next l) hp hlt] at htrue
  contradiction

private def replay : ℕ → ℕ → Replay → Bool
  | 0, _, _ => true
  | fuel + 1, i, s =>
    match s.find with
    | none => false
    | some m => (i + 1 < 116 || m != i + 1) && replay fuel (i + 1) (s.push m)

private theorem replay_spec {fuel i : ℕ} {s : Replay} (hs : s.Valid (terms i))
    (h : replay fuel i s = true) : ∀ n, i < n → n ≤ i + fuel → 116 ≤ n → a n ≠ n := by
  induction fuel generalizing i s with
  | zero => omega
  | succ fuel ih =>
    rw [replay] at h
    split at h
    · contradiction
    next m hm =>
      obtain ⟨he, hmb⟩ := s.find_spec hs hm
      simp only [Bool.and_eq_true] at h
      obtain ⟨hnf, hrec⟩ := h
      have hs' : (s.push m).Valid (terms (i + 1)) := by
        rw [terms, he]
        exact s.push_valid hs hmb
      intro n hn hu hlo
      by_cases hn' : n = i + 1
      · subst n
        have hnfi : m ≠ i + 1 := by simpa [show ¬ i + 1 < 116 by omega] using hnf
        simpa [a, terms, he] using hnfi
      · exact ih hs' hrec n (by omega) (by omega) hlo

/-- The candidate index is unused and at least the previous term. -/
def H1 : Prop :=
  ∀ i : ℕ, 512 < i + 1 → a i ≤ i + 1 → i + 1 ∉ terms i →
    dstr (i + 1 - a i) <:+: (terms i).reverse.flatMap dstr ∨
      ∃ m : ℕ, 0 < m ∧ m < i + 1 ∧ m ∉ terms i ∧
        ¬ dstr (Int.natAbs ((m : ℤ) - (a i : ℤ))) <:+: (terms i).reverse.flatMap dstr

/-- The candidate index and every smaller candidate lie below the previous term. -/
def H2 : Prop :=
  ∀ i : ℕ, 512 < i + 1 → i + 1 < a i → i + 1 ∉ terms i →
    dstr (a i - (i + 1)) <:+: (terms i).reverse.flatMap dstr ∨
      ∃ m : ℕ, 0 < m ∧ m < i + 1 ∧ m ∉ terms i ∧
        ¬ dstr (a i - m) <:+: (terms i).reverse.flatMap dstr

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem replay_checked : replay 512 0 start = true := by decide +kernel

/-- There are no fixed points from index 116 through 512. -/
theorem no_fixed_through_512 (n : ℕ) (hn : 116 ≤ n) (hb : n ≤ 512) : a n ≠ n :=
  replay_spec start_valid replay_checked n (by omega) (by omega) hn

theorem main : H1 → H2 → OMA.R_oeis_a357377_R2.H2 := by
  intro h1 h2 n hn
  by_cases hb : n ≤ 512
  · exact no_fixed_through_512 n hn hb
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro hfix
  have hnext : next (terms i) = i + 1 := by simpa [a, terms] using hfix
  let good : Set ℕ := {m | 0 < m ∧ m ∉ terms i ∧
    ¬ dstr (Int.natAbs ((m : ℤ) - (a i : ℤ))) <:+: historyDigits (terms i)}
  have hnInf : sInf good = i + 1 := hnext
  have hnGood : i + 1 ∈ good := by
    have hex : good.Nonempty := by
      by_contra! hempty
      rw [hempty, Nat.sInf_empty] at hnInf
      omega
    exact hnInf ▸ Nat.sInf_mem hex
  have rejectSmall (m : ℕ) (hm : m < i + 1) (hmGood : m ∈ good) : False := by
    have := Nat.sInf_le hmGood
    omega
  rcases le_or_gt (a i) (i + 1) with ha | ha
  · rcases h1 i (by omega) ha hnGood.2.1 with hd | ⟨m, hpos, hlt, hmem, hd⟩
    · exact hnGood.2.2 (by rwa [Int.natAbs_natCast_sub_natCast_of_ge ha])
    · exact rejectSmall m hlt ⟨hpos, hmem, hd⟩
  · rcases h2 i (by omega) ha hnGood.2.1 with hd | ⟨m, hpos, hlt, hmem, hd⟩
    · exact hnGood.2.2 (by rwa [Int.natAbs_natCast_sub_natCast_of_le ha.le])
    · exact rejectSmall m hlt ⟨hpos, hmem,
        by rwa [Int.natAbs_natCast_sub_natCast_of_le (show m ≤ a i by omega)]⟩

end OMA.R_oeis_a357377_R2_H2_R1
