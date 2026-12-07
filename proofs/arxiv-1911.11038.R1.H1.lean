import OMAReductions.R_arxiv_1911_11038_R1

/-!
For a complement B, the s-th entry of the counting row records how many
subsets violate a tail inequality even with s additional elements of slack.
Beyond the largest possible omitted part, adding one position adds adjacent
entries. Thus a componentwise comparison of two rows propagates to every
larger ground interval.
-/

namespace H1911

open Finset
open scoped BigOperators

/-- Count the failures on the first n positions with s units of slack. -/
def bad (B : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, s => if n+1 ∈ B then
      bad B n s + (if s=0 then 2^n else bad B n (s-1))
    else bad B n (s+1) + bad B n s

end H1911

namespace H1911

open Finset
open scoped BigOperators


private def tailCard (A : Finset ℕ) (x : ℕ) := (A.filter (x ≤ ·)).card
private def fits (A M : Finset ℕ) (s : ℕ) : Prop :=
  ∀ x ∈ M, tailCard M x ≤ tailCard A x + s

private lemma tail_ins {z x : ℕ} {A : Finset ℕ} (hz : ∀ a ∈ A, a < z) (hx : x ≤ z) :
    tailCard (insert z A) x = tailCard A x + 1 := by
  have ha : z ∉ A := fun h => (Nat.lt_irrefl _ (hz z h))
  simp [tailCard, Finset.filter_insert, hx, ha]

private lemma tail_high {z : ℕ} {A : Finset ℕ} (hz : ∀ a ∈ A, a < z) :
    tailCard A z = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_eq_empty_iff.mpr fun x hx => Nat.not_le.mpr (hz x hx)

private lemma fits_add_cap {z s : ℕ} {A M : Finset ℕ}
    (ha : ∀ x ∈ A, x < z) (hm : ∀ x ∈ M, x < z) :
    fits (insert z A) M s ↔ fits A M (s+1) := by
  unfold fits
  apply forall_congr' fun x => forall_congr' fun hx => ?_
  rw [tail_ins ha (hm x hx).le]
  omega

private lemma fits_add_both {z s : ℕ} {A M : Finset ℕ}
    (ha : ∀ x ∈ A, x < z) (hm : ∀ x ∈ M, x < z) :
    fits (insert z A) (insert z M) s ↔ fits A M s := by
  unfold fits
  rw [Finset.forall_mem_insert]
  simp only [tail_ins ha (le_refl z), tail_ins hm (le_refl z), tail_high ha, tail_high hm,
    Nat.zero_add, Nat.le_add_right, true_and]
  apply forall_congr' fun x => forall_congr' fun hx => ?_
  rw [tail_ins ha (hm x hx).le, tail_ins hm (hm x hx).le]
  omega

private lemma fits_add_req_zero {z : ℕ} {A M : Finset ℕ}
    (ha : ∀ x ∈ A, x < z) (hm : ∀ x ∈ M, x < z) :
    ¬ fits A (insert z M) 0 := by
  intro h
  have hh := h z (Finset.mem_insert_self ..)
  simp [tail_ins hm (le_refl z), tail_high hm, tail_high ha] at hh

private lemma fits_add_req_succ {z s : ℕ} {A M : Finset ℕ}
    (ha : ∀ x ∈ A, x < z) (hm : ∀ x ∈ M, x < z) :
    fits A (insert z M) (s+1) ↔ fits A M s := by
  unfold fits
  rw [Finset.forall_mem_insert]
  simp only [tail_ins hm (le_refl z), tail_high hm, tail_high ha, Nat.zero_add,
    Nat.succ_le_succ_iff, Nat.zero_le, true_and]
  apply forall_congr' fun x => forall_congr' fun hx => ?_
  rw [tail_ins hm (hm x hx).le]
  omega

private noncomputable def failures (n : ℕ) (A : Finset ℕ) (s : ℕ) : ℕ := by
  classical
  exact ∑ M ∈ (Icc 1 n).powerset, if fits A M s then 0 else 1

private lemma icc_next (n : ℕ) : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

/-- Split subsets according to membership of the new largest position. -/
private lemma failures_bad (B : Finset ℕ) (n s : ℕ) :
    failures n (Icc 1 n \ B) s = bad B n s := by
  classical
  induction n generalizing s with
  | zero => simp [failures, bad, fits]
  | succ n ih =>
    have hgt {S : Finset ℕ} (hS : S ⊆ Icc 1 n) : ∀ x ∈ S, x < n+1 :=
      fun x hx => Nat.lt_succ_of_le (mem_Icc.mp (hS hx)).2
    let A := Icc 1 n \ B
    have ha := hgt (S := A) sdiff_subset
    have hz : n+1 ∉ Icc 1 n := by simp
    unfold failures
    rw [icc_next, sum_powerset_insert hz, bad]
    by_cases hB : n+1 ∈ B
    · rw [if_pos hB]
      have hA : insert (n+1) (Icc 1 n) \ B = A := by
        ext x
        simp only [A, mem_sdiff, mem_insert]
        grind
      rw [hA]
      congr 1
      · exact ih s
      · cases s with
        | zero =>
          calc
            _ = ∑ _M ∈ (Icc 1 n).powerset, (1 : ℕ) := by
              apply sum_congr rfl
              intro M hM
              rw [if_neg (fits_add_req_zero ha (hgt (mem_powerset.mp hM)))]
            _ = _ := by simp
        | succ s =>
          simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
          rw [← ih s]
          apply sum_congr rfl
          intro M hM
          rw [fits_add_req_succ ha (hgt (mem_powerset.mp hM))]
    · rw [if_neg hB]
      have hA : insert (n+1) (Icc 1 n) \ B = insert (n+1) A := by
        ext x
        simp only [A, mem_sdiff, mem_insert]
        grind
      rw [hA, ← ih (s+1), ← ih s]
      congr 1
      · apply sum_congr rfl
        intro M hM
        rw [fits_add_cap ha (hgt (mem_powerset.mp hM))]
      · apply sum_congr rfl
        intro M hM
        rw [fits_add_both ha (hgt (mem_powerset.mp hM))]

theorem count_bad (N : ℕ) (B : Finset ℕ) :
    {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧ ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤
      ((Finset.Icc 1 N \ B).filter (x ≤ ·)).card}.ncard + bad B N 0 = 2^N := by
  classical
  let P := (Icc 1 N).powerset
  let A := Icc 1 N \ B
  have hg : {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧ ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤
      ((Finset.Icc 1 N \ B).filter (x ≤ ·)).card} =
      (↑(P.filter (fun M => fits A M 0)) : Set (Finset ℕ)) := by
    ext M
    simp [P, fits, tailCard, A]
  rw [hg, Set.ncard_coe_finset, ← failures_bad]
  unfold failures
  change (P.filter (fun M => fits A M 0)).card + (∑ M ∈ P, if fits A M 0 then 0 else 1) = _
  have hb : (∑ M ∈ P, if fits A M 0 then (0 : ℕ) else 1) =
      (P.filter (fun M => ¬ fits A M 0)).card := by
    calc
      _ = ∑ M ∈ P, if ¬ fits A M 0 then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro M _
        by_cases h : fits A M 0 <;> simp [h]
      _ = _ := Finset.sum_boole _ _
  rw [hb, card_filter_add_card_filter_not]
  simp [P]

end H1911
namespace H1911

/-- Bit x - 1 records membership of the positive part x. -/
def mask (B : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mask B n + (if n+1 ∈ B then 2^n else 0)

def entry (a : List ℕ) (s : ℕ) : ℕ := a[s]?.getD 0

def sweep (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::bs => (a+b)::sweep b bs

/-- Add adjacent entries, extending the row by zeros on the right. -/
def pascal : List ℕ → List ℕ
  | [] => []
  | x::xs => sweep x xs

/-- At an omitted position, taking that position with zero slack rejects all lower subsets. -/
def row : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, b =>
    let q := 2^n
    if b < q then pascal (row n b)
    else pascal (q :: row n (b-q))

def upper : ℕ → List ℕ → List ℕ
  | 0, l => l
  | m+1, l => pascal (upper m l)

end H1911
namespace H1911

private theorem entry_cons_zero (x : ℕ) (l : List ℕ) : entry (x::l) 0 = x := rfl
private theorem entry_cons_succ (x : ℕ) (l : List ℕ) (s : ℕ) :
    entry (x::l) (s+1) = entry l s := rfl

private theorem pascal_cons (x : ℕ) (l : List ℕ) :
    pascal (x::l) = (x + entry l 0)::pascal l := by
  cases l with
  | nil => simp [pascal, sweep, entry]
  | cons y l => rfl

theorem entry_pascal (l : List ℕ) (s : ℕ) :
    entry (pascal l) s = entry l (s+1) + entry l s := by
  induction l generalizing s with
  | nil => simp [pascal, entry]
  | cons x l ih =>
    rw [pascal_cons]
    cases s with
    | zero => simp only [entry_cons_succ, entry_cons_zero, Nat.add_comm]
    | succ s => exact ih s

private theorem mask_lt (B : Finset ℕ) (n : ℕ) : mask B n < 2^n := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [mask, pow_succ]
    split <;> omega

theorem bad_row (B : Finset ℕ) (n s : ℕ) :
    bad B n s = entry (row n (mask B n)) s := by
  induction n generalizing s with
  | zero => simp [bad, row, entry]
  | succ n ih =>
    have hlt := mask_lt B n
    by_cases h : n+1 ∈ B
    · simp only [bad, mask, h, if_true, row, Nat.not_lt_of_ge (Nat.le_add_left _ _),
        if_false, Nat.add_sub_cancel, entry_pascal, entry_cons_succ]
      cases s with
      | zero => simp [entry_cons_zero, ih]
      | succ s => simp [entry_cons_succ, ih]
    · simp [bad, mask, h, row, hlt, entry_pascal, ih]

theorem bad_upper (B : Finset ℕ) (d m s : ℕ) (hb : B ⊆ Finset.Icc 1 d) :
    bad B (d+m) s = entry (upper m (row d (mask B d))) s := by
  induction m generalizing s with
  | zero => exact bad_row B d s
  | succ m ih =>
    have hn : d+m+1 ∉ B := fun h => by have := (Finset.mem_Icc.mp (hb h)).2; omega
    change bad B ((d+m)+1) s = entry (pascal (upper m (row d (mask B d)))) s
    rw [bad, if_neg hn, entry_pascal, ih, ih]

theorem upper_extend (m t : ℕ) (a b : List ℕ)
    (h : ∀ s, entry (upper m a) s ≤ entry (upper m b) s) (s : ℕ) :
    entry (upper (m+t) a) s ≤ entry (upper (m+t) b) s := by
  induction t generalizing s with
  | zero => exact h s
  | succ t ih =>
    simp only [Nat.add_succ, upper, entry_pascal]
    exact Nat.add_le_add (ih _) (ih _)

theorem upper_mono_time (a : List ℕ) {m t : ℕ} (h : m ≤ t) (s : ℕ) :
    entry (upper m a) s ≤ entry (upper t a) s := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [upper, entry_pascal]
    omega

end H1911

namespace H1911

/-- Base 2^80 keeps the verified row entries in separate digits throughout the finite check. -/
def radix : ℕ := 1208925819614629174706176

def fastStep (a : ℕ) := a + a / radix

def fastRow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b =>
    let q := 2^n
    if b < q then fastStep (fastRow n b)
    else fastStep (q + radix * fastRow n (b-q))

def fastUpper : ℕ → ℕ → ℕ
  | 0, a => a
  | m+1, a => fastStep (fastUpper m a)

def fastEntry : ℕ → ℕ → ℕ
  | a, 0 => a % radix
  | a, s+1 => fastEntry (a/radix) s

private theorem fastEntry_zero (s : ℕ) : fastEntry 0 s = 0 := by
  induction s with
  | zero => simp [fastEntry]
  | succ s ih => simpa [fastEntry] using ih

private def packDigits : List ℕ → ℕ
  | [] => 0
  | x::xs => x + radix * packDigits xs

private def boundedDigits (l : List ℕ) (M : ℕ) : Prop := ∀ x ∈ l, x ≤ M

private lemma sweep_bounded {M a : ℕ} {l : List ℕ}
    (ha : a ≤ M) (hl : boundedDigits l M) : boundedDigits (sweep a l) (M*2) := by
  induction l generalizing a with
  | nil => simpa [sweep, boundedDigits] using (show a ≤ M*2 by omega)
  | cons b l ih =>
    have hb := hl b (by simp)
    have htail := ih hb (fun x hx => hl x (by simp [hx]))
    intro x hx
    rcases List.mem_cons.mp hx with he | he
    · omega
    · exact htail x he

private lemma pascal_bounded {M : ℕ} {l : List ℕ} (hl : boundedDigits l M) :
    boundedDigits (pascal l) (M*2) := by
  cases l with
  | nil => simp [pascal, boundedDigits]
  | cons x l => exact sweep_bounded (hl x (by simp)) (fun y hy => hl y (by simp [hy]))

private lemma row_bounded (d b : ℕ) : boundedDigits (row d b) (2^d) := by
  induction d generalizing b with
  | zero => simp [row, boundedDigits]
  | succ d ih =>
    rw [pow_succ, row]
    split
    · exact pascal_bounded (ih _)
    · apply pascal_bounded
      intro y hy
      rcases List.mem_cons.mp hy with he | hm
      · omega
      · exact ih _ y hm

private lemma upper_bounded (m d b : ℕ) : boundedDigits (upper m (row d b)) (2^(d+m)) := by
  induction m with
  | zero => simpa [upper] using row_bounded d b
  | succ m ih =>
    rw [Nat.add_succ d m, pow_succ, upper]
    exact pascal_bounded ih

private lemma pow_lt_radix {d : ℕ} (h : d ≤ 75) : 2^d < radix :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)

private lemma packed_div {x : ℕ} {l : List ℕ} (hx : x < radix) :
    packDigits (x::l) / radix = packDigits l := by
  rw [packDigits, Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt hx, Nat.zero_add]

private lemma packed_mod {x : ℕ} {l : List ℕ} (hx : x < radix) :
    packDigits (x::l) % radix = x := by
  simp [packDigits, Nat.add_mod, Nat.mod_eq_of_lt hx]

private lemma pack_entry {l : List ℕ} (hl : ∀ x ∈ l, x < radix) (s : ℕ) :
    fastEntry (packDigits l) s = entry l s := by
  induction l generalizing s with
  | nil => simp [packDigits, fastEntry_zero, entry]
  | cons x l ih =>
    have hx := hl x (by simp)
    cases s with
    | zero => exact packed_mod hx
    | succ s =>
      rw [fastEntry, packed_div hx]
      exact ih (fun y hy => hl y (by simp [hy])) s

private lemma pack_sweep (a : ℕ) (l : List ℕ) :
    packDigits (sweep a l) = a + (radix+1) * packDigits l := by
  induction l generalizing a with
  | nil => simp [sweep, packDigits]
  | cons b l ih =>
    simp only [sweep, packDigits, ih]
    ring

private lemma pack_step {l : List ℕ} (hl : ∀ x ∈ l, x < radix) :
    packDigits (pascal l) = fastStep (packDigits l) := by
  cases l with
  | nil => simp [pascal, packDigits, fastStep]
  | cons x l =>
    rw [pascal, pack_sweep, fastStep, packed_div (hl x (by simp)), packDigits]
    ring

private lemma pack_row (d b : ℕ) (hd : d ≤ 75) : packDigits (row d b) = fastRow d b := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    have hpow := pow_lt_radix (d := d) (by omega)
    rw [row, fastRow]
    split
    · rw [pack_step (fun x hx => lt_of_le_of_lt (row_bounded _ _ x hx) hpow), ih _ (by omega)]
    · rw [pack_step, packDigits, ih _ (by omega)]
      intro x hx
      rcases List.mem_cons.mp hx with he | hm
      · omega
      · exact lt_of_le_of_lt (row_bounded _ _ x hm) hpow

private lemma pack_upper (d b m : ℕ) (h : d+m ≤ 75) :
    packDigits (upper m (row d b)) = fastUpper m (fastRow d b) := by
  induction m with
  | zero => exact pack_row _ _ h
  | succ m ih =>
    rw [upper, fastUpper, pack_step, ih (by omega)]
    exact fun x hx => lt_of_le_of_lt (upper_bounded _ _ _ x hx) (pow_lt_radix (by omega))

theorem fast_correct (d b m s : ℕ) (h : d+m ≤ 75) :
    fastEntry (fastUpper m (fastRow d b)) s = entry (upper m (row d b)) s := by
  rw [← pack_upper d b m h]
  exact pack_entry (fun x hx => lt_of_le_of_lt (upper_bounded _ _ _ x hx) (pow_lt_radix h)) _

end H1911

namespace H1911
open Finset

def mass (B : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mass B n + (if n+1 ∈ B then n+1 else 0)

/-- Enumerate masks of subsets of the first n positive integers with prescribed sum. -/
def parts : ℕ → ℕ → List ℕ
  | 0, d => if d = 0 then [0] else []
  | n+1, d =>
    parts n d ++ (if n+1 ≤ d then
      (parts n (d-(n+1))).map (· + 2^n) else [])

theorem mask_parts_mass (B : Finset ℕ) (n : ℕ) :
    mask B n ∈ parts n (mass B n) := by
  induction n with
  | zero => simp [mass, mask, parts]
  | succ n ih =>
    by_cases h : n+1 ∈ B
    · simp only [mask, mass, if_pos h, parts, List.mem_append]
      right
      have hl : n+1 ≤ mass B n + (n+1) := by omega
      rw [if_pos hl, Nat.add_sub_cancel]
      exact List.mem_map.mpr ⟨_, ih, rfl⟩
    · simp only [mask, mass, if_neg h, Nat.add_zero, parts, List.mem_append]
      exact Or.inl ih

theorem mass_eq_sum (B : Finset ℕ) (n : ℕ) : mass B n =
    ∑ x ∈ (Icc 1 n).filter (· ∈ B), x := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have hi : insert (n+1) (Icc 1 n) = Icc 1 (n+1) :=
      insert_Icc_right_eq_Icc_succ (a:=1) (b:=n) (Nat.succ_pos n)
    rw [← hi]
    by_cases h : n+1 ∈ B <;> simp [filter_insert, h, mass, ih, add_comm]

theorem mask_parts {B : Finset ℕ} {d : ℕ} (hb : B ⊆ Icc 1 d)
    (hs : (∑ x ∈ B,x) = d) : mask B d ∈ parts d d := by
  have he : (Icc 1 d).filter (· ∈ B) = B := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hb h,h⟩⟩
  have hm := mask_parts_mass B d
  rwa [mass_eq_sum, he, hs] at hm

/-- The number of extra positions at which the certificate switches candidates. -/
def cut (d : ℕ) : ℕ :=
  ([0,0,0,0,2,3,2,4,7,8,5,8,11,16,17,11,15,19,25,31,32,22,27,33,41,49] : List ℕ)[d]?.getD 0

def revJ (d : ℕ) : ℕ :=
  if d ≤ 3 then 3 else if d ≤ 6 then 4 else if d ≤ 10 then 5
  else if d ≤ 15 then 6 else if d ≤ 21 then 7 else 8

def revK (d : ℕ) : ℕ := revJ d * (revJ d - 1) / 2 - d

def revSet (d : ℕ) : Finset ℕ := (Icc 1 (revJ d-1)).erase (revK d)

theorem rev_facts {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 25) :
    revSet d ⊆ Icc 1 d ∧ (∑ x ∈ revSet d,x) = d ∧
    0 < revJ d ∧ revK d < revJ d ∧ (d=2 ∨ revJ d ≤ d) := by
  interval_cases d <;> decide

theorem rev_two : revSet 2 = {2} := by decide

end H1911
namespace H1911
open Finset

def fastRowsLe : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => x == 0
  | n+1, x, y => decide (x % radix ≤ y % radix) && fastRowsLe n (x/radix) (y/radix)

theorem le_of_fastRowsLe {n x y : ℕ} (h : fastRowsLe n x y = true) (s : ℕ) :
    fastEntry x s ≤ fastEntry y s := by
  induction n generalizing x y s with
  | zero =>
    have hx : x = 0 := by simpa [fastRowsLe] using h
    simp [hx, fastEntry_zero]
  | succ n ih =>
    simp only [fastRowsLe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases s with
    | zero => exact h.1
    | succ s => exact ih h.2 s

/-- Check the last early case and compare full rows at the crossover. -/
def runCert (d : ℕ) : Bool :=
  let m := cut d
  let lx := fastEntry (fastRow d (mask {d} d)) 0
  let rv := fastUpper m (fastRow d (mask (revSet d) d))
  (parts d d).all fun b =>
    let l := fastRow d b
    (decide (m = 0) || decide (fastEntry (fastUpper (m-1) l) 0 ≤ lx)) &&
      fastRowsLe 6 (fastUpper m l) rv

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem runCert_all {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 25) : runCert d = true := by
  interval_cases d <;> decide +kernel

private theorem cut_bound {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 25) : d + cut d ≤ 75 := by
  interval_cases d <;> decide

theorem early_le {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 25) {B : Finset ℕ}
    (hb : B ⊆ Icc 1 d) (hs : (∑ x ∈ B,x)=d) (hc : 0 < cut d) :
    entry (upper (cut d - 1) (row d (mask B d))) 0 ≤ entry (row d (mask {d} d)) 0 := by
  have hall := runCert_all hd hu
  change List.all _ _ = true at hall
  have hx := List.all_eq_true.mp hall _ (mask_parts hb hs)
  simp only [Bool.and_eq_true] at hx
  have hh : fastEntry (fastUpper (cut d-1) (fastRow d (mask B d))) 0 ≤
      fastEntry (fastRow d (mask {d} d)) 0 := by simpa [Nat.ne_of_gt hc] using hx.1
  have hcut := cut_bound hd hu
  rw [← fast_correct d (mask B d) (cut d-1) 0 (by omega)]
  exact hh.trans_eq (fast_correct d (mask {d} d) 0 0 (by omega))

theorem late_le {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 25) {B : Finset ℕ}
    (hb : B ⊆ Icc 1 d) (hs : (∑ x ∈ B,x)=d) (s : ℕ) :
    entry (upper (cut d) (row d (mask B d))) s ≤
    entry (upper (cut d) (row d (mask (revSet d) d))) s := by
  have hall := runCert_all hd hu
  change List.all _ _ = true at hall
  have hx := List.all_eq_true.mp hall _ (mask_parts hb hs)
  simp only [Bool.and_eq_true] at hx
  rw [← fast_correct _ _ _ _ (cut_bound hd hu), ← fast_correct _ _ _ _ (cut_bound hd hu)]
  exact le_of_fastRowsLe hx.2 s

end H1911
namespace H1911

open Finset
open scoped BigOperators

/-- Transfer the two finite comparisons to all numbers of extra positions. -/
theorem best_bad (d m : ℕ) (hd : 2 ≤ d) (hu : d ≤ 25) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 d ∧ (∑ x ∈ B, x) = d ∧
      (B = {d} ∨ ∃ j k : ℕ, 0 < j ∧ j ≤ d ∧ k < j ∧ B = (Icc 1 (j-1)).erase k) ∧
      ∀ C : Finset ℕ, C ⊆ Icc 1 d → (∑ x ∈ C, x) = d → bad C (d+m) 0 ≤ bad B (d+m) 0 := by
  by_cases hm : m < cut d
  · have hlex : ({d} : Finset ℕ) ⊆ Icc 1 d := by simp; omega
    refine ⟨{d}, hlex, by simp, Or.inl rfl, ?_⟩
    intro C hC hs
    rw [bad_upper C d m 0 hC, bad_upper {d} d m 0 hlex]
    calc
      _ ≤ _ := upper_mono_time _ (show m ≤ cut d-1 by omega) 0
      _ ≤ _ := early_le hd hu hC hs (by omega)
      _ ≤ _ := upper_mono_time _ (Nat.zero_le m) 0
  · obtain ⟨hsub,hsum,hj,hk,hj'⟩ := rev_facts hd hu
    refine ⟨revSet d,hsub,hsum,?_,?_⟩
    · rcases hj' with rfl | hjd
      · exact Or.inl rev_two
      · exact Or.inr ⟨revJ d, revK d, hj, hjd, hk, rfl⟩
    · intro C hC hs
      rw [bad_upper C d m 0 hC, bad_upper (revSet d) d m 0 hsub]
      have h := upper_extend (cut d) (m-cut d) _ _ (late_le hd hu hC hs) 0
      simpa only [show cut d + (m-cut d) = m by omega] using h

end H1911
namespace H1911

open Finset
open scoped BigOperators

private theorem interval_sum1911 (N : ℕ) : (∑ x ∈ Icc 1 N, x) = (N+1).choose 2 := by
  simpa using Nat.sum_Icc_choose N 1

end H1911

open H1911 in
open Finset in
theorem OMA.solution : OMA.R_arxiv_1911_11038_R1.H1 := by
  classical
  intro N v _ _ hlo hhi d hd hu
  change 2 ≤ d at hd
  change d ≤ 25 at hu
  have hdc : (N+1).choose 2 = N.choose 2 + N := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have hdN : d ≤ N := by dsimp [d]; omega
  have htotal : d + v = (N+1).choose 2 := Nat.sub_add_cancel hhi
  obtain ⟨B, hB, hsB, hshape, hbest⟩ := best_bad d (N-d) hd hu
  have hBN : B ⊆ Icc 1 N := fun x hx => by
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp (hB hx)
    exact mem_Icc.mpr ⟨hx₁,hx₂.trans hdN⟩
  have hsplit (S : Finset ℕ) (hs : S ⊆ Icc 1 N) :
      (∑ x ∈ Icc 1 N \ S, x) + (∑ x ∈ S, x) = (N+1).choose 2 := by
    rw [← interval_sum1911]
    exact sum_sdiff (f := fun x : ℕ => x) hs
  refine ⟨Icc 1 N \ B, ⟨sdiff_subset, ?_⟩, ?_, ?_⟩
  · have h := hsplit B hBN
    omega
  · rcases hshape with rfl | ⟨j,k,hj,hjd,hk,rfl⟩
    · exact Or.inl ⟨d, hdN, sdiff_singleton_eq_erase _ _⟩
    · refine Or.inr ⟨j,k,hj,hjd.trans hdN,hk,?_⟩
      ext x
      by_cases hzero : k = 0 <;>
        simp [hzero,Finset.mem_Icc] <;> omega
  · intro μ hμ
    obtain ⟨hμN,hsμ⟩ := hμ
    let C := Icc 1 N \ μ
    have hsC : (∑ x ∈ C, x) = d := by
      have hh := hsplit μ hμN
      change (∑ x ∈ C, x) + _ = _ at hh
      omega
    have hCd : C ⊆ Icc 1 d := by
      intro x hx
      refine mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hx).1).1, ?_⟩
      rw [← hsC]
      exact single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hx
    have hcmp := hbest C hCd hsC
    rw [show d+(N-d) = N by omega] at hcmp
    let cnt (S : Finset ℕ) := {T : Finset ℕ | T ⊆ Icc 1 N ∧
      ∀ x ∈ T, (T.filter (x ≤ ·)).card ≤ (S.filter (x ≤ ·)).card}.ncard
    have hA : cnt (Icc 1 N \ B) + bad B N 0 = 2^N := count_bad N B
    have hM : cnt (Icc 1 N \ C) + bad C N 0 = 2^N := count_bad N C
    rw [show Icc 1 N \ C = μ from Finset.sdiff_sdiff_eq_self hμN] at hM
    change cnt (Icc 1 N \ B) ≤ cnt μ
    omega
