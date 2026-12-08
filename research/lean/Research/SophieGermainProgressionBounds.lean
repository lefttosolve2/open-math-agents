import Research.SophieGermainPrimeShifts

/-!
# Optimal prefix lengths for Sophie Germain prime shifts in arithmetic progressions

For moduli with up to one, two, three, four, or five distinct prime factors, the
optimal uniform numbers of prefixes are 3, 6, 11, 23, and 37. A residue cover
must hit each listed offset with a prime dividing the modulus. Counting the
largest residue class at each step gives a finite search. The arithmetic bridge
identifies the offsets with actual Sophie Germain partial sums and uses
Dirichlet's theorem to obtain arbitrarily large starts in each admissible class.
-/

namespace SophieCoveringVerifier

/-- Prefix sums beginning at the first Sophie Germain prime. -/
def prefixOffsets : List ℕ :=
  [2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359,
   1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309,
   6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200]

/-- Any cover has a class at least as large as the average fiber. -/
private theorem large_fiber {s P : Finset ℕ} {n r : ℕ} (hs : r < s.card)
    (hP : P.card ≤ r) (hcover : ∀ x ∈ s, ∃ p ∈ P, p ∣ n+x) :
    ∃ p ∈ P, s.card ≤ r * (s.filter (fun x => p ∣ n+x)).card := by
  by_contra! h
  have sub : s ⊆ P.biUnion (fun p => s.filter fun x => p ∣ n+x) := by
    intro x hx
    obtain ⟨p,hp,hd⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hx,hd⟩⟩
  have hsum := (Finset.card_le_card sub).trans (Finset.card_biUnion_le)
  have hne : P.Nonempty := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨p,hp,_⟩ := hcover x hx
    exact ⟨p,hp⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne h
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge ((Nat.mul_le_mul_left r hsum).trans' (Nat.mul_le_mul_right s.card hP))) hlt

/-- Discard small classes before computing their intersection with the remaining offsets. -/
def check (deck : List (ℕ × Finset ℕ)) : ℕ → Finset ℕ → List ℕ → Bool
  | 0, s, _ => decide (0 < s.card)
  | r+1, s, used =>
    decide (2*(r+1) < s.card) && deck.all fun (p,t) =>
      used.contains p || decide ((r+1)*t.card < s.card) ||
      decide ((r+1)*(s ∩ t).card < s.card) || check deck r (s \ t) (p :: used)

/-- A passing search certifies that the remaining primes cannot cover every shift.
The candidate table needs to represent only classes that cover at least three offsets. -/
theorem escapes_of_check {L : List ℕ} {n : ℕ} {deck : List (ℕ × Finset ℕ)}
    (hcap : ∀ {s : Finset ℕ} {p : ℕ}, s ⊆ L.toFinset → p.Prime →
      2 < (s.filter (fun x => p ∣ n+x)).card →
      ∃ t, (p,t) ∈ deck ∧ ∀ x ∈ s, x ∈ t ↔ p ∣ n+x) (r : ℕ) {s P : Finset ℕ}
    {used : List ℕ} (hs : s ⊆ L.toFinset) (hu : ∀ p ∈ P, p ∉ used)
    (hP : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ r) (hc : check deck r s used = true) :
    ∃ x ∈ s, ∀ p ∈ P, ¬p ∣ n+x := by
  induction r generalizing s P used with
  | zero =>
    have hem : P = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (of_decide_eq_true hc)
    exact ⟨x,hx,by simp [hem]⟩
  | succ r ih =>
    by_contra! h
    obtain ⟨hsz,hall⟩ := Bool.and_eq_true_iff.mp hc
    have hsz' : 2*(r+1) < s.card := of_decide_eq_true hsz
    obtain ⟨p,hp,hd⟩ := large_fiber (by omega : r+1 < s.card) hr h
    have h₂ : 2 < (s.filter (fun x => p ∣ n+x)).card := by
      by_contra! hsmall
      have := hd.trans (Nat.mul_le_mul_left (r+1) hsmall)
      omega
    obtain ⟨t,ht,heq⟩ := hcap hs (hP p hp) h₂
    have he : s.filter (fun x => p ∣ n+x) = s ∩ t := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact and_congr_right fun hx => (heq x hx).symm
    rw [he] at hd
    have hfull := hd.trans (Nat.mul_le_mul_left (r+1) (Finset.card_le_card Finset.inter_subset_right))
    have hb := List.all_eq_true.mp hall (p,t) ht
    have hrec : check deck r (s \ t) (p :: used) = true := by
      simpa [hu p hp, Nat.not_lt_of_ge hfull, Nat.not_lt_of_ge hd] using hb
    obtain ⟨x,hx,hxP⟩ := ih (P := P.erase p) (Finset.sdiff_subset.trans hs)
      (by grind) (by grind) (by simp [Finset.card_erase_of_mem hp]; omega) hrec
    obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨q,hq,hqd⟩ := h x hxs
    by_cases hqp : q = p
    · exact hxt ((heq x hxs).2 (hqp ▸ hqd))
    · exact hxP q (Finset.mem_erase.mpr ⟨hqp,hq⟩) hqd

-- A prime hitting three offsets a < b < c divides gcd (b-a) (c-a).
-- The following common multiple and its prime factorization are checked below.
private def tripleMultiple : ℕ := 9074811668883353394603336334736494949524228169263888760610270277356000
private def tripleFactors : List ℕ :=
  [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 83, 89, 97, 101, 107, 113, 151, 167, 199, 211, 251, 271, 337, 457, 617, 809, 907]
-- Each row gives one residue class containing at least three of the 37 offsets.
-- The completeness test recomputes each class directly from its modulus and an offset.
private def tripleClasses : List (ℕ × List ℕ) :=
  [(2, [2, 10, 44, 114, 250, 452, 756, 1126, 1598, 2130, 2782, 3632, 4566, 5668, 6962, 8304, 9766, 11336, 13200]),
   (2, [5, 21, 73, 167, 339, 583, 935, 1359, 1849, 2423, 3201, 4075, 5075, 6309, 7621, 9023, 10527, 12247]),
   (3, [2, 5, 44, 167, 452, 935, 1598, 2423, 3632, 5075, 6962, 9023, 11336]),
   (3, [10, 73, 250, 583, 1126, 1849, 2782, 4075, 5668, 7621, 9766, 12247]),
   (3, [21, 114, 339, 756, 1359, 2130, 3201, 4566, 6309, 8304, 10527, 13200]),
   (5, [2, 167, 452, 2782, 3632, 6962, 10527, 12247]),
   (5, [5, 10, 250, 935, 2130, 4075, 5075, 13200]),
   (5, [21, 756, 1126, 3201, 4566, 7621, 9766, 11336]),
   (5, [44, 114, 339, 1359, 1849, 6309, 8304]),
   (5, [73, 583, 1598, 2423, 5668, 9023]),
   (7, [2, 44, 114, 583, 1598, 2130, 3201, 4566, 6309, 8304]),
   (7, [5, 250, 5668, 7621, 13200]),
   (7, [10, 73, 339, 2782, 11336]),
   (7, [21, 756, 5075, 9023]),
   (7, [167, 1126, 3632, 10527]),
   (7, [452, 935, 6962, 12247]),
   (7, [1359, 1849, 2423, 4075, 9766]),
   (11, [2, 167, 3632]),
   (11, [10, 21, 2782, 6962, 8304]),
   (11, [44, 583, 935, 3201, 10527, 13200]),
   (11, [114, 1126, 5075, 12247]),
   (11, [339, 7621, 9766]),
   (11, [452, 1849, 4566]),
   (11, [1359, 6309, 11336]),
   (11, [1598, 2423, 5668, 9023]),
   (13, [5, 44, 2423, 3632, 5075, 13200]),
   (13, [10, 114, 452, 8304, 10527]),
   (13, [21, 73, 1126]),
   (13, [167, 583, 2130]),
   (13, [250, 1849, 3201, 4566, 7621, 9766]),
   (13, [339, 9023, 12247]),
   (13, [2782, 5668, 11336]),
   (17, [5, 73, 583, 2130, 3201, 7621]),
   (17, [10, 44, 452, 4566]),
   (17, [21, 1126, 10527]),
   (17, [114, 250, 4075]),
   (17, [756, 8304, 9766, 13200]),
   (17, [2423, 5075, 6962]),
   (19, [2, 21, 1598, 2130, 5075, 7621]),
   (19, [10, 1359, 2423]),
   (19, [44, 1849, 4566, 5668]),
   (19, [167, 452, 756]),
   (19, [6309, 8304, 10527]),
   (23, [21, 44, 3632, 13200]),
   (23, [73, 3201, 4075]),
   (23, [114, 1126, 2782]),
   (23, [250, 756, 11336]),
   (23, [452, 935, 5075]),
   (23, [583, 2423, 7621]),
   (29, [2, 756, 6962]),
   (29, [44, 73, 4075]),
   (29, [167, 1849, 9766]),
   (29, [2130, 4566, 5668]),
   (31, [2, 250, 9023, 12247]),
   (31, [5, 935, 2423, 3632]),
   (31, [21, 114, 11336]),
   (31, [452, 6962, 10527]),
   (31, [1359, 5668, 7621]),
   (37, [44, 1598, 2782, 5668]),
   (37, [73, 1849, 7621]),
   (37, [167, 3201, 6309, 10527]),
   (37, [250, 583, 13200]),
   (37, [339, 3632, 5075, 6962]),
   (37, [756, 1126, 8304]),
   (41, [44, 167, 3201, 9023]),
   (41, [73, 114, 5075]),
   (41, [250, 1849, 2423]),
   (43, [5, 8304, 9766]),
   (43, [250, 5668, 10527, 12247]),
   (47, [73, 167, 2423]),
   (47, [5075, 9023, 10527]),
   (53, [21, 339, 3201]),
   (53, [114, 167, 1598, 4566]),
   (53, [1849, 4075, 11336]),
   (59, [5, 1126, 1598]),
   (59, [44, 339, 8304]),
   (59, [114, 6309, 9023]),
   (59, [2423, 4075, 5668]),
   (61, [73, 1598, 5075]),
   (61, [2130, 5668, 9023]),
   (67, [452, 5075, 7621]),
   (73, [21, 167, 11336]),
   (73, [250, 1126, 6309]),
   (83, [167, 250, 4566, 6309]),
   (89, [250, 339, 3632]),
   (97, [583, 1359, 4075]),
   (101, [3201, 9766, 13200]),
   (107, [114, 756, 6962]),
   (113, [583, 5668, 10527]),
   (151, [167, 2130, 6962, 12247]),
   (167, [5, 339, 9023]),
   (199, [339, 2130, 6309]),
   (211, [583, 1849, 9023]),
   (251, [21, 2782, 8304]),
   (271, [10, 4075, 9766]),
   (337, [452, 1126, 12247]),
   (457, [21, 935, 1849]),
   (617, [756, 5075, 6309]),
   (809, [10, 10527, 11336]),
   (907, [452, 1359, 11336])]

private theorem tripleFactors_prod : tripleFactors.prod = tripleMultiple := by decide +kernel
private theorem tripleFactors_prime : ∀ p ∈ tripleFactors, Nat.Prime p := by decide +kernel

private theorem mem_factors_of_dvd {F : List ℕ} {p : ℕ}
    (hF : ∀ q ∈ F, Nat.Prime q) (hp : p.Prime) (hd : p ∣ F.prod) : p ∈ F := by
  induction F with
  | nil => simp [hp.not_dvd_one] at hd
  | cons a F ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · have ha := hF a (by simp)
      exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime ha).mp h).resolve_left hp.ne_one))
    · exact List.mem_cons_of_mem a (ih (by grind) h)

private def dividesTriples (L : List ℕ) (m : ℕ) : Bool :=
  L.all fun a => L.all fun b => decide (b ≤ a) || L.all fun c =>
    decide (c ≤ b) || decide (m % (Nat.gcd (b-a) (c-a)) = 0)

set_option maxRecDepth 100000 in
private theorem triples_checked : dividesTriples prefixOffsets tripleMultiple = true := by decide +kernel

private def listsClasses (L F : List ℕ) (D : List (ℕ × List ℕ)) : Bool :=
  F.all fun p => L.all fun a =>
    let t := L.filter (fun x => x%p == a%p)
    decide (t.length ≤ 2) || D.contains (p,t)

set_option maxRecDepth 100000 in
private theorem classes_checked : listsClasses prefixOffsets tripleFactors tripleClasses = true := by decide +kernel

private def tripleDeck : List (ℕ × Finset ℕ) :=
  tripleClasses.map fun (p,t) => (p,t.toFinset)

private theorem three_sorted {s : Finset ℕ} (h : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  grind

private theorem triple_captures {s : Finset ℕ} {p n : ℕ}
    (hs : s ⊆ prefixOffsets.toFinset) (hp : p.Prime)
    (hh : 2 < (s.filter (fun x => p ∣ n+x)).card) :
    ∃ t, (p,t) ∈ tripleDeck ∧ ∀ x ∈ s, x ∈ t ↔ p ∣ n+x := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc⟩ := three_sorted hh
  obtain ⟨ha,had⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hbd⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc,hcd⟩ := Finset.mem_filter.mp hc
  have haL := List.mem_toFinset.mp (hs ha)
  have hbL := List.mem_toFinset.mp (hs hb)
  have hcL := List.mem_toFinset.mp (hs hc)
  have eqv (x : ℕ) : x % p = a % p ↔ p ∣ n+x := by
    change x ≡ a [MOD p] ↔ _
    have a0 := Nat.modEq_zero_iff_dvd.mpr had
    exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_left n).trans a0),
      fun h => Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr h).trans a0.symm)⟩
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp triples_checked a haL) b hbL
  simp [Nat.not_le_of_gt hab] at h₁
  have h₂ := h₁ c hcL
  simp [Nat.not_le_of_gt hbc] at h₂
  have hd : p ∣ tripleMultiple := (Nat.dvd_gcd
    ((Nat.modEq_iff_dvd' hab.le).mp ((eqv b).2 hbd).symm)
    ((Nat.modEq_iff_dvd' (hab.trans hbc).le).mp ((eqv c).2 hcd).symm)).trans
      (Nat.dvd_of_mod_eq_zero h₂)
  rw [← tripleFactors_prod] at hd
  have hpF := mem_factors_of_dvd tripleFactors_prime hp hd
  let t := prefixOffsets.filter (fun x => x%p == a%p)
  have heq (x) (hx : x ∈ s) : x ∈ t.toFinset ↔ p ∣ n+x := by
    simp [t, List.mem_toFinset.mp (hs hx), eqv]
  have hsz : 2 < t.length := by
    have sub : s.filter (fun x => p ∣ n+x) ⊆ t.toFinset := by
      intro x hx
      obtain ⟨hx, hd⟩ := Finset.mem_filter.mp hx
      exact (heq x hx).mpr hd
    exact hh.trans_le ((Finset.card_le_card sub).trans (List.toFinset_card_le t))
  have ht := List.all_eq_true.mp (List.all_eq_true.mp classes_checked p hpF) a haL
  change (decide (t.length ≤ 2) || tripleClasses.contains (p,t)) = true at ht
  have hmem : (p,t) ∈ tripleClasses := by simpa [Nat.not_le_of_gt hsz] using ht
  exact ⟨t.toFinset, List.mem_map.mpr ⟨_,hmem,rfl⟩, heq⟩

private theorem escapes_take {K r : ℕ}
    (hc : check tripleDeck r (prefixOffsets.take K).toFinset [] = true)
    (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ r) :
    ∃ x ∈ prefixOffsets.take K, ∀ p ∈ P, ¬p ∣ n+x := by
  have hs : (prefixOffsets.take K).toFinset ⊆ prefixOffsets.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  simpa using escapes_of_check triple_captures r hs (by simp) hp hr hc (n := n)

set_option maxRecDepth 100000 in
theorem escapes_one (n : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ 1) :
    ∃ x ∈ prefixOffsets.take 3, ∀ p ∈ P, ¬p ∣ n+x :=
  escapes_take (by decide +kernel) n P hp hr

set_option maxRecDepth 100000 in
theorem escapes_two (n : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ 2) :
    ∃ x ∈ prefixOffsets.take 6, ∀ p ∈ P, ¬p ∣ n+x :=
  escapes_take (by decide +kernel) n P hp hr

set_option maxRecDepth 100000 in
theorem escapes_three (n : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ 3) :
    ∃ x ∈ prefixOffsets.take 11, ∀ p ∈ P, ¬p ∣ n+x :=
  escapes_take (by decide +kernel) n P hp hr

set_option maxRecDepth 100000 in
theorem escapes_four (n : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ 4) :
    ∃ x ∈ prefixOffsets.take 23, ∀ p ∈ P, ¬p ∣ n+x :=
  escapes_take (by decide +kernel) n P hp hr

set_option maxRecDepth 100000 in
theorem escapes_five (n : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ 5) :
    ∃ x ∈ prefixOffsets.take 37, ∀ p ∈ P, ¬p ∣ n+x :=
  escapes_take (by decide +kernel) n P hp hr

end SophieCoveringVerifier


namespace A066818

open SophieCoveringVerifier

/-- Optimal uniform prefix lengths for moduli with one through five distinct prime factors. -/
def progressionCutoff (i : Fin 5) : ℕ := [3, 6, 11, 23, 37][i.val]!

private def firstPrimes : List ℕ := [
    2, 3, 5, 11, 23, 29, 41, 53, 83,
    89, 113, 131, 173, 179, 191, 233, 239, 251,
    281, 293, 359, 419, 431, 443, 491, 509, 593,
    641, 653, 659, 683, 719, 743, 761, 809, 911,
    953]

private theorem prefix_table (i : Fin 37) : partialSum (i.val+1) = prefixOffsets[i.val]! := by
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  let ds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
  let quick (x : ℕ) := decide (1 < x) && ds.all (fun d => decide (d=x ∨ ¬ d ∣ x))
  have small : ∀ d : Fin 44, d.val.Prime → d.val ∈ ds := by decide +kernel
  have nontrivial : ∀ d ∈ ds, 1 < d := by decide +kernel
  have ok (x : ℕ) (hx : x ≤ 1907) : quick x = true ↔ x.Prime := by
    simp only [quick, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hx1,ha⟩
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
      have hl : x.minFac < 44 := by nlinarith only [hs,hx]
      have hp := Nat.minFac_prime (by omega : x ≠ 1)
      rcases ha x.minFac (small ⟨_,hl⟩ hp) with he | nd
      · exact hn (he ▸ hp)
      · exact nd (Nat.minFac_dvd x)
    · intro hp
      refine ⟨hp.one_lt,fun d hd => ?_⟩
      by_cases dvd : d ∣ x
      · exact Or.inl ((hp.eq_one_or_self_of_dvd d dvd).resolve_left (by have := nontrivial d hd; omega))
      · exact Or.inr dvd
  have rows : (List.range 954).all (fun j =>
      (quick j && quick (2*j+1)) == firstPrimes.contains j) := by decide +kernel
  have mem (j : ℕ) (hj : j < 954) : P j ↔ j ∈ firstPrimes := by
    have eq := beq_iff_eq.mp (List.all_eq_true.mp rows j (List.mem_range.mpr hj))
    change j.Prime ∧ (2*j+1).Prime ↔ _
    rw [← ok j (by omega), ← ok _ (by omega), ← Bool.and_eq_true, eq, List.contains_iff_mem]
  have counts : ∀ u : Fin 37, firstPrimes[u.val]! < 954 ∧ firstPrimes[u.val]! ∈ firstPrimes ∧
      Nat.count (fun p => p ∈ firstPrimes) firstPrimes[u.val]! = u := by decide +kernel
  have values (u : Fin 37) : sg u.val = firstPrimes[u.val]! := by
    let q := firstPrimes[u.val]!
    obtain ⟨hlt,hm,hct⟩ := counts u
    have cnt : Nat.count P q = Nat.count (fun p => p ∈ firstPrimes) q := by
      simp only [Nat.count_eq_card_filter_range]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro z hz
      exact mem z ((Finset.mem_range.mp hz).trans hlt)
    change Nat.nth P u.val = q
    rw [← show Nat.count P q = u.val from cnt.trans hct]
    exact Nat.nth_count ((mem q hlt).mpr hm)
  have tab : ∀ u : Fin 37, (∑ j ∈ Finset.range (u.val+1), firstPrimes[j]!) =
      prefixOffsets[u.val]! := by decide +kernel
  refine Eq.trans (Finset.sum_congr rfl ?_) (tab i)
  intro j hj
  exact values ⟨j,by have := Finset.mem_range.mp hj; have := i.isLt; omega⟩

private def excludedModulus (i : Fin 5) : ℕ := [3,33,42,798,4830][i.val]!

private def excludedClass (i : Fin 5) : ℕ := [1,1,5,593,4373][i.val]!

/-- Every smaller cutoff fails on a specific arithmetic progression. -/
theorem smaller_cutoffs_fail (i : Fin 5) :
    ∃ d a : ℕ, 0 < d ∧ a < d ∧ d.primeFactors.card = i.val+1 ∧
      ∀ n > d, n ≡ a [MOD d] → ∀ k, 0 < k → k < progressionCutoff i →
        ¬ (n + partialSum k).Prime := by
  have cert : ∀ v : Fin 5, 0 < excludedModulus v ∧ excludedClass v < excludedModulus v ∧
      (excludedModulus v).primeFactors.card = v.val+1 ∧ progressionCutoff v ≤ 37 ∧
      ∀ j : Fin 37, j.val+1 < progressionCutoff v →
        ¬ (excludedClass v + prefixOffsets[j.val]!).Coprime (excludedModulus v) := by decide +kernel
  obtain ⟨hd,ha,hcard,hK,bad⟩ := cert i
  refine ⟨_,_,hd,ha,hcard,?_⟩
  intro n hn hr k hk hsmall hp
  let j : Fin 37 := ⟨k-1,by omega⟩
  have he : j.val+1 = k := by dsimp [j]; omega
  have hsum := prefix_table j
  rw [he] at hsum
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
  apply bad j (by omega)
  rw [← hsum]
  exact (hr.add_right (partialSum k)).gcd_eq.symm.trans hc


private theorem prime_prefix_of_escape (i : Fin 5) {a d : ℕ} (hd : 0 < d)
    (esc : ∃ x ∈ prefixOffsets.take (progressionCutoff i),
      ∀ p ∈ d.primeFactors, ¬p ∣ a+x) :
    ∃ k : ℕ, 0 < k ∧ k ≤ progressionCutoff i ∧ ∀ A : ℕ, ∃ n > A,
      n ≡ a [MOD d] ∧ (n+partialSum k).Prime := by
  obtain ⟨x,hx,hfree⟩ := esc
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
  have len : prefixOffsets.length = 37 := by decide
  have jlim : j < min (progressionCutoff i) 37 := by simpa only [List.length_take,len] using hj
  have jfull : j < prefixOffsets.length := by omega
  have val : prefixOffsets[j]! = x := by
    simpa only [List.getElem_take, getElem!_pos prefixOffsets j jfull] using he
  have shift : partialSum (j+1) = x := (prefix_table ⟨j,by omega⟩).trans val
  have cop : (a+x).Coprime d := by
    by_contra hn
    obtain ⟨p,hp,hax,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact hfree p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩) hax
  refine ⟨j+1,by omega,by omega,?_⟩
  intro A
  obtain ⟨p,hp,hprime,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (A+x) hd.ne' cop
  have e : p-x+x = p := Nat.sub_add_cancel (by omega)
  rw [← e] at hr
  exact ⟨p-x,by omega,hr.add_right_cancel' x,by rwa [shift,e]⟩


/-- With at most i+1 prime divisors in the modulus, one of the first
3, 6, 11, 23, 37 prefixes, respectively, works at arbitrarily large
starts in any prescribed class. The index is fixed throughout each class. -/
theorem sharp_progression_cutoffs (i : Fin 5) {d : ℕ} (hd : 0 < d)
    (hr : d.primeFactors.card ≤ i.val+1) (a : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ progressionCutoff i ∧ ∀ A : ℕ, ∃ n > A,
      n ≡ a [MOD d] ∧ (n+partialSum k).Prime := by
  apply prime_prefix_of_escape i hd
  have prime (p : ℕ) (hp : p ∈ d.primeFactors) := (Nat.mem_primeFactors.mp hp).1
  fin_cases i
  · exact escapes_one a d.primeFactors prime hr
  · exact escapes_two a d.primeFactors prime hr
  · exact escapes_three a d.primeFactors prime hr
  · exact escapes_four a d.primeFactors prime hr
  · exact escapes_five a d.primeFactors prime hr

#print axioms smaller_cutoffs_fail
#print axioms sharp_progression_cutoffs

end A066818
