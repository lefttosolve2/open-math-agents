import OMAStatements.S_oeis_a227183
import Mathlib

/-!
# Proof of OEIS A227183

We establish the three claims for `a k = (parts (runs (Nat.bits k))).sum` via an explicit chain of
bijections:
1. `Nat.bits` / `fromBits` between `ℕ` and bit lists that are either empty or end in `true`.
2. `runs` / `unruns` between such bit lists and lists of positive natural numbers.
3. `parts` / `unparts` between lists of positive natural numbers and weakly increasing lists of
   positive natural numbers.
4. `Multiset.ofList` / `Multiset.sort (· ≤ ·)` between weakly increasing positive lists summing to
   `n` and `Nat.Partition n`.

The upper bound `k ≤ 2 ^ n - 1` follows from `(Nat.bits k).length = (runs (Nat.bits k)).sum ≤ a k`,
and attainment `a (2 ^ n - 1) = n` follows from `Nat.bits (2 ^ n - 1) = List.replicate n true`.
-/

namespace OMA.S_oeis_a227183_proof

open OMA.S_oeis_a227183

/-! ### Part 1: Properties of `Nat.bits` and `fromBits` -/

private def ValidBits (bs : List Bool) : Prop :=
  bs = [] ∨ bs.getLast? = some true

private def fromBits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (fromBits bs)

private lemma fromBits_bits (k : ℕ) : fromBits (Nat.bits k) = k := by
  induction k using Nat.binaryRec with
  | zero => simp [fromBits]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp [fromBits]
    · have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun hn => h ⟨hn, rfl⟩
          exact Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
        · exact Nat.bits_append_bit n true (fun _ => rfl)
      rw [hbits, fromBits, ih]

private lemma validBits_bits (k : ℕ) : ValidBits (Nat.bits k) := by
  induction k using Nat.binaryRec with
  | zero => left; simp
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      left; simp
    · have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun hn => h ⟨hn, rfl⟩
          exact Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
        · exact Nat.bits_append_bit n true (fun _ => rfl)
      rw [hbits]
      rcases ih with hnil | hlast
      · have hn0 : n = 0 := by
          have := congrArg fromBits hnil
          simpa [fromBits, fromBits_bits] using this
        subst hn0
        have hb : b = true := by
          cases b <;> simp_all
        subst hb
        right; simp [hnil]
      · right
        have hne' : Nat.bits n ≠ [] := by
          intro h0; simp [h0] at hlast
        rw [List.getLast?_cons_of_ne_nil hne']
        exact hlast

private lemma fromBits_ne_zero_of_getLast?_eq_some_true :
    ∀ bs : List Bool, bs.getLast? = some true → fromBits bs ≠ 0
  | [], h => by simp at h
  | [b], h => by
    simp at h
    subst h
    decide
  | b :: b' :: bs, h => by
    have h' : (b' :: bs).getLast? = some true := by
      simpa using h
    have ih := fromBits_ne_zero_of_getLast?_eq_some_true (b' :: bs) h'
    simp only [fromBits]
    intro h0
    have := Nat.bit_eq_zero_iff.mp h0
    exact ih this.1

private lemma bits_fromBits : ∀ bs : List Bool, ValidBits bs → Nat.bits (fromBits bs) = bs
  | [], _ => by simp [fromBits]
  | [b], h => by
    rcases h with hnil | hlast
    · cases hnil
    · simp at hlast
      subst hlast
      decide
  | b :: b' :: bs, h => by
    rcases h with hnil | hlast
    · cases hnil
    · have hlast' : (b' :: bs).getLast? = some true := by
        simpa using hlast
      have hne : fromBits (b' :: bs) ≠ 0 :=
        fromBits_ne_zero_of_getLast?_eq_some_true (b' :: bs) hlast'
      have ih := bits_fromBits (b' :: bs) (Or.inr hlast')
      rw [fromBits, Nat.bits_append_bit _ b (fun h0 => absurd h0 hne), ih]

private lemma lt_two_pow_bits_length (k : ℕ) : k < 2 ^ (Nat.bits k).length := by
  induction k using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun hn => h ⟨hn, rfl⟩
          exact Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
        · exact Nat.bits_append_bit n true (fun _ => rfl)
      rw [hbits, List.length_cons, pow_succ]
      cases b <;> simp [Nat.bit] <;> omega

private lemma bits_two_pow_sub_one (n : ℕ) : Nat.bits (2 ^ n - 1) = List.replicate n true := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hbit : 2 ^ (n + 1) - 1 = Nat.bit true (2 ^ n - 1) := by
      simp [Nat.bit, pow_succ]
      omega
    rw [hbit, Nat.bits_append_bit _ true (by simp), ih, List.replicate_succ]

/-! ### Part 2: `runs` and `unruns` -/

private lemma runsAux_pos :
    ∀ (l : List Bool) (b : Bool) (c : ℕ), 1 ≤ c → ∀ r ∈ runsAux l b c, 1 ≤ r
  | [], _, _, hc, r, hr => by
    simp [runsAux] at hr
    omega
  | x :: l, b, c, hc, r, hr => by
    simp only [runsAux] at hr
    split_ifs at hr
    · exact runsAux_pos l b (c + 1) (by omega) r hr
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hc
      · exact runsAux_pos l x 1 (by omega) r hr

private lemma runs_pos (l : List Bool) : ∀ r ∈ runs l, 1 ≤ r := by
  cases l with
  | nil => simp [runs]
  | cons x l => exact runsAux_pos l x 1 (by omega)

private lemma runsAux_sum :
    ∀ (l : List Bool) (b : Bool) (c : ℕ), (runsAux l b c).sum = l.length + c
  | [], _, c => by simp [runsAux]
  | x :: l, b, c => by
    simp only [runsAux]
    split_ifs
    · rw [runsAux_sum l b (c + 1), List.length_cons]
      omega
    · rw [List.sum_cons, runsAux_sum l x 1, List.length_cons]
      omega

private lemma runs_sum (l : List Bool) : (runs l).sum = l.length := by
  cases l with
  | nil => simp [runs]
  | cons x l =>
    simp [runs, runsAux_sum]

private def unrunsAux : Bool → List ℕ → List Bool
  | _, [] => []
  | b, r :: rs => List.replicate r b ++ unrunsAux (!b) rs

private def unruns (rs : List ℕ) : List Bool :=
  unrunsAux (decide (rs.length % 2 = 1)) rs

private lemma runsAux_replicate_append :
    ∀ (m : ℕ) (b : Bool) (rest : List Bool) (c : ℕ),
      runsAux (List.replicate m b ++ rest) b c = runsAux rest b (c + m)
  | 0, _, _, _ => by simp
  | m + 1, b, rest, c => by
    simp only [List.replicate_succ, List.cons_append, runsAux, ↓reduceIte]
    rw [runsAux_replicate_append m b rest (c + 1)]
    congr 1
    omega

private lemma runsAux_unrunsAux :
    ∀ (rs : List ℕ) (b : Bool) (c : ℕ),
      (∀ r ∈ rs, 1 ≤ r) → runsAux (unrunsAux (!b) rs) b c = c :: rs
  | [], _, _, _ => by simp [unrunsAux, runsAux]
  | r :: rs, b, c, hpos => by
    have hr : 1 ≤ r := hpos r (by simp)
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [unrunsAux, List.replicate_succ, List.cons_append, runsAux]
    have hne : (!b) ≠ b := by cases b <;> decide
    simp only [hne, ↓reduceIte]
    rw [runsAux_replicate_append, runsAux_unrunsAux rs (!b) (1 + r') hpos']
    simp [Nat.add_comm]

private lemma runs_unrunsAux (b : Bool) (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    runs (unrunsAux b rs) = rs := by
  cases rs with
  | nil => simp [unrunsAux, runs]
  | cons r rs =>
    have hr : 1 ≤ r := hpos r (by simp)
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [unrunsAux, List.replicate_succ, List.cons_append, runs]
    rw [runsAux_replicate_append, runsAux_unrunsAux rs b (1 + r') hpos']
    simp [Nat.add_comm]

private lemma runs_unruns (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    runs (unruns rs) = rs :=
  runs_unrunsAux _ rs hpos

private lemma unrunsAux_ne_nil {b : Bool} {r : ℕ} {rs : List ℕ} (hr : 1 ≤ r) :
    unrunsAux b (r :: rs) ≠ [] := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp [unrunsAux]

private lemma getLast?_unrunsAux :
    ∀ (rs : List ℕ) (b : Bool),
      rs ≠ [] → (∀ r ∈ rs, 1 ≤ r) →
        (unrunsAux b rs).getLast? = some (if rs.length % 2 = 1 then b else !b)
  | [], _, hne, _ => absurd rfl hne
  | [r], b, _, hpos => by
    have hr : 1 ≤ r := hpos r (by simp)
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp [unrunsAux, List.getLast?_replicate]
  | r :: r2 :: rs, b, _, hpos => by
    have hr2 : 1 ≤ r2 := hpos r2 (by simp)
    have hpos' : ∀ x ∈ r2 :: rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    have hne' : unrunsAux (!b) (r2 :: rs) ≠ [] := unrunsAux_ne_nil hr2
    rw [unrunsAux]
    rw [List.getLast?_append_of_ne_nil _ hne']
    rw [getLast?_unrunsAux (r2 :: rs) (!b) (List.cons_ne_nil _ _) hpos']
    simp only [List.length_cons, Bool.not_not]
    split_ifs <;> first | rfl | omega

private lemma validBits_unruns (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    ValidBits (unruns rs) := by
  cases rs with
  | nil => left; simp [unruns, unrunsAux]
  | cons r rs =>
    right
    rw [unruns, getLast?_unrunsAux (r :: rs) _ (List.cons_ne_nil _ _) hpos]
    split_ifs <;> simp_all

private lemma unrunsAux_runsAux :
    ∀ (l : List Bool) (b : Bool) (c : ℕ),
      unrunsAux b (runsAux l b c) = List.replicate c b ++ l
  | [], b, c => by simp [runsAux, unrunsAux]
  | x :: l, b, c => by
    simp only [runsAux]
    split_ifs with h
    · rcases h with rfl
      rw [unrunsAux_runsAux l x (c + 1), List.replicate_succ', List.append_assoc]
      simp
    · have hx : x = !b := by cases x <;> cases b <;> simp_all
      rcases hx with rfl
      simp only [unrunsAux]
      rw [unrunsAux_runsAux l (!b) 1]
      simp

private lemma unruns_runs (bs : List Bool) (hv : ValidBits bs) :
    unruns (runs bs) = bs := by
  cases bs with
  | nil => simp [runs, unruns, unrunsAux]
  | cons x l =>
    have hlast : (x :: l).getLast? = some true := by
      rcases hv with hnil | hlast
      · cases hnil
      · exact hlast
    have hpos : ∀ r ∈ runs (x :: l), 1 ≤ r := runs_pos (x :: l)
    have hne : runs (x :: l) ≠ [] := by
      intro h0
      have := runs_sum (x :: l)
      simp [h0] at this
    have heq : unrunsAux x (runs (x :: l)) = x :: l := by
      simpa [runs] using unrunsAux_runsAux l x 1
    have hget : (unrunsAux x (runs (x :: l))).getLast? = some true := by
      rw [heq]; exact hlast
    rw [getLast?_unrunsAux (runs (x :: l)) x hne hpos] at hget
    have hx : x = decide ((runs (x :: l)).length % 2 = 1) := by
      by_cases h : (runs (x :: l)).length % 2 = 1
      · simp [h] at hget ⊢
        exact hget
      · simp [h] at hget ⊢
        exact hget
    rw [unruns, ← hx, heq]

/-! ### Part 3: `parts` and `unparts` -/

private def unpartsAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, q :: qs => (q - prev + 1) :: unpartsAux q qs

private def unparts : List ℕ → List ℕ
  | [] => []
  | p :: ps => p :: unpartsAux p ps

private lemma partsAux_ge :
    ∀ (rs : List ℕ) (p : ℕ), (∀ r ∈ rs, 1 ≤ r) → ∀ q ∈ partsAux p rs, p ≤ q
  | [], _, _, _, hq => by simp [partsAux] at hq
  | r :: rs, p, hpos, q, hq => by
    have hr : 1 ≤ r := hpos r (by simp)
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [partsAux, List.mem_cons] at hq
    rcases hq with rfl | hq
    · omega
    · have := partsAux_ge rs (p + r - 1) hpos' q hq
      omega

private lemma partsAux_pairwise :
    ∀ (rs : List ℕ) (p : ℕ), (∀ r ∈ rs, 1 ≤ r) → (partsAux p rs).Pairwise (· ≤ ·)
  | [], _, _ => by simp [partsAux]
  | r :: rs, p, hpos => by
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [partsAux, List.pairwise_cons]
    exact ⟨partsAux_ge rs (p + r - 1) hpos', partsAux_pairwise rs (p + r - 1) hpos'⟩

private lemma parts_pairwise (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    (parts rs).Pairwise (· ≤ ·) := by
  cases rs with
  | nil => simp [parts]
  | cons r rs =>
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [parts, List.pairwise_cons]
    exact ⟨partsAux_ge rs r hpos', partsAux_pairwise rs r hpos'⟩

private lemma parts_pos (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    ∀ p ∈ parts rs, 1 ≤ p := by
  cases rs with
  | nil => simp [parts]
  | cons r rs =>
    have hr : 1 ≤ r := hpos r (by simp)
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    intro q hq
    simp only [parts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hr
    · have := partsAux_ge rs r hpos' q hq
      omega

private lemma unpartsAux_pos :
    ∀ (qs : List ℕ) (prev : ℕ), ∀ r ∈ unpartsAux prev qs, 1 ≤ r
  | [], _, _, hr => by simp [unpartsAux] at hr
  | q :: qs, prev, r, hr => by
    simp only [unpartsAux, List.mem_cons] at hr
    rcases hr with rfl | hr
    · omega
    · exact unpartsAux_pos qs q r hr

private lemma unparts_pos (ps : List ℕ) (hpos : ∀ p ∈ ps, 1 ≤ p) :
    ∀ r ∈ unparts ps, 1 ≤ r := by
  cases ps with
  | nil => simp [unparts]
  | cons p ps =>
    intro r hr
    simp only [unparts, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hpos r (by simp)
    · exact unpartsAux_pos ps p r hr

private lemma unpartsAux_partsAux :
    ∀ (rs : List ℕ) (p : ℕ), 1 ≤ p → (∀ r ∈ rs, 1 ≤ r) → unpartsAux p (partsAux p rs) = rs
  | [], _, _, _ => by simp [partsAux, unpartsAux]
  | r :: rs, p, hp, hpos => by
    have hr : 1 ≤ r := hpos r (by simp)
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [partsAux, unpartsAux]
    rw [unpartsAux_partsAux rs (p + r - 1) (by omega) hpos']
    congr 1
    omega

private lemma unparts_parts (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    unparts (parts rs) = rs := by
  cases rs with
  | nil => simp [parts, unparts]
  | cons r rs =>
    have hr : 1 ≤ r := hpos r (by simp)
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [parts, unparts]
    rw [unpartsAux_partsAux rs r hr hpos']

private lemma partsAux_unpartsAux :
    ∀ (qs : List ℕ) (prev : ℕ),
      qs.Pairwise (· ≤ ·) → (∀ q ∈ qs, prev ≤ q) → partsAux prev (unpartsAux prev qs) = qs
  | [], _, _, _ => by simp [unpartsAux, partsAux]
  | q :: qs, prev, hpw, hle => by
    have hq : prev ≤ q := hle q (by simp)
    rw [List.pairwise_cons] at hpw
    simp only [unpartsAux, partsAux]
    have hsub : prev + (q - prev + 1) - 1 = q := by omega
    rw [hsub, partsAux_unpartsAux qs q hpw.2 hpw.1]

private lemma parts_unparts (ps : List ℕ) (hpw : ps.Pairwise (· ≤ ·)) :
    parts (unparts ps) = ps := by
  cases ps with
  | nil => simp [unparts, parts]
  | cons p ps =>
    rw [List.pairwise_cons] at hpw
    simp only [unparts, parts]
    rw [partsAux_unpartsAux ps p hpw.2 hpw.1]

private lemma sum_le_partsAux_sum :
    ∀ (rs : List ℕ) (p : ℕ), 1 ≤ p → (∀ r ∈ rs, 1 ≤ r) → rs.sum ≤ (partsAux p rs).sum
  | [], _, _, _ => by simp [partsAux]
  | r :: rs, p, hp, hpos => by
    have hr : 1 ≤ r := hpos r (by simp)
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [partsAux, List.sum_cons]
    have ih := sum_le_partsAux_sum rs (p + r - 1) (by omega) hpos'
    omega

private lemma sum_le_parts_sum (rs : List ℕ) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    rs.sum ≤ (parts rs).sum := by
  cases rs with
  | nil => simp [parts]
  | cons r rs =>
    have hr : 1 ≤ r := hpos r (by simp)
    have hpos' : ∀ x ∈ rs, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [parts, List.sum_cons]
    have := sum_le_partsAux_sum rs r hr hpos'
    omega

/-! ### Part 4: Bijection with `Nat.Partition n` and main theorem -/

private lemma sort_ofList_of_pairwise (ps : List ℕ) (hpw : ps.Pairwise (· ≤ ·)) :
    (Multiset.ofList ps).sort (· ≤ ·) = ps := by
  have hperm : ((Multiset.ofList ps).sort (· ≤ ·)).Perm ps := by
    rw [← Multiset.coe_eq_coe]
    exact Multiset.sort_eq (Multiset.ofList ps) (· ≤ ·)
  have hpw' : ((Multiset.ofList ps).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort (Multiset.ofList ps) (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw' hpw

private def equivPartition (n : ℕ) : {k : ℕ // a k = n} ≃ Nat.Partition n where
  toFun := fun ⟨k, hk⟩ =>
    { parts := Multiset.ofList (parts (runs (Nat.bits k)))
      parts_pos := fun hi => by
        have hpos := parts_pos (runs (Nat.bits k)) (runs_pos (Nat.bits k)) _ hi
        omega
      parts_sum := by simpa [a] using hk }
  invFun := fun P =>
    ⟨fromBits (unruns (unparts (P.parts.sort (· ≤ ·)))), by
      set ps := P.parts.sort (· ≤ ·)
      have hpw : ps.Pairwise (· ≤ ·) := Multiset.pairwise_sort P.parts (· ≤ ·)
      have hps_pos : ∀ p ∈ ps, 1 ≤ p := by
        intro p hp
        have hp' : p ∈ P.parts := (Multiset.mem_sort (· ≤ ·)).mp hp
        exact P.parts_pos hp'
      have hunp_pos : ∀ r ∈ unparts ps, 1 ≤ r := unparts_pos ps hps_pos
      have hv : ValidBits (unruns (unparts ps)) := validBits_unruns _ hunp_pos
      simp only [a]
      rw [bits_fromBits _ hv, runs_unruns _ hunp_pos, parts_unparts ps hpw]
      have hsum : ps.sum = P.parts.sum := by
        rw [← Multiset.sum_coe]
        exact congrArg Multiset.sum (Multiset.sort_eq P.parts (· ≤ ·))
      rw [hsum, P.parts_sum]⟩
  left_inv := fun ⟨k, _⟩ => by
    ext
    dsimp only
    have hr_pos : ∀ r ∈ runs (Nat.bits k), 1 ≤ r := runs_pos (Nat.bits k)
    have hpw : (parts (runs (Nat.bits k))).Pairwise (· ≤ ·) := parts_pairwise _ hr_pos
    rw [sort_ofList_of_pairwise _ hpw, unparts_parts _ hr_pos, unruns_runs _ (validBits_bits k),
      fromBits_bits]
  right_inv := fun P => by
    ext1
    dsimp only
    set ps := P.parts.sort (· ≤ ·)
    have hpw : ps.Pairwise (· ≤ ·) := Multiset.pairwise_sort P.parts (· ≤ ·)
    have hps_pos : ∀ p ∈ ps, 1 ≤ p := by
      intro p hp
      have hp' : p ∈ P.parts := (Multiset.mem_sort (· ≤ ·)).mp hp
      exact P.parts_pos hp'
    have hunp_pos : ∀ r ∈ unparts ps, 1 ≤ r := unparts_pos ps hps_pos
    have hv : ValidBits (unruns (unparts ps)) := validBits_unruns _ hunp_pos
    rw [bits_fromBits _ hv, runs_unruns _ hunp_pos, parts_unparts ps hpw]
    exact Multiset.sort_eq P.parts (· ≤ ·)

private lemma a_two_pow_sub_one (n : ℕ) : a (2 ^ n - 1) = n := by
  cases n with
  | zero => simp [a, runs, parts]
  | succ n =>
    simp only [a, bits_two_pow_sub_one, List.replicate_succ, runs]
    have h : runsAux (List.replicate n true) true 1 = [n + 1] := by
      have := runsAux_replicate_append n true [] 1
      simp only [List.append_nil, runsAux] at this
      rw [this]
      congr 1
      omega
    rw [h]
    simp [parts, partsAux]

private lemma le_two_pow_sub_one_of_a_eq (n k : ℕ) (hk : a k = n) : k ≤ 2 ^ n - 1 := by
  have hlen : (Nat.bits k).length ≤ n := by
    calc (Nat.bits k).length
        = (runs (Nat.bits k)).sum := (runs_sum (Nat.bits k)).symm
      _ ≤ (parts (runs (Nat.bits k))).sum := sum_le_parts_sum _ (runs_pos (Nat.bits k))
      _ = n := hk
  have hlt : k < 2 ^ n :=
    lt_of_lt_of_le (lt_two_pow_bits_length k) (Nat.pow_le_pow_right (by norm_num) hlen)
  omega

theorem main_proof :
    ∀ n : ℕ, Set.ncard {k : ℕ | a k = n} = Fintype.card (Nat.Partition n) ∧
      a (2 ^ n - 1) = n ∧ ∀ k : ℕ, a k = n → k ≤ 2 ^ n - 1 := by
  intro n
  refine ⟨?_, a_two_pow_sub_one n, le_two_pow_sub_one_of_a_eq n⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (equivPartition n)).trans Nat.card_eq_fintype_card

end OMA.S_oeis_a227183_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227183.main :=
  OMA.S_oeis_a227183_proof.main_proof
