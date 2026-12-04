import OMAReductions.R_mo_514640_R2

/-!
The metric dimension of H(4,6) is ten. The upper bound uses Alireza
Abdollahi's ten probes, posted in MathOverflow question 514640. The
original four-column enumeration and earlier Lean upper bound are due
to joce (Left to Solve note 529216).

For the lower bound, suppose nine probes distinguish all words. Choose
letters in the first three positions and record the nine match counts.
The checked finite census shows that these vectors realise every unit
difference and some pair difference among each three distinct rows.
With six choices of letter in the fourth position, either two choices
are absent, one is absent and another occurs once, or three occur once.
In each case the recorded differences force two equal full responses.

The finite checks cover every admissible colour partition. The packed
tables propose permutations and witnesses. Lean independently verifies
these certificates by kernel reduction.
-/

namespace HammingExtension

open Finset

abbrev Row := Fin 9
abbrev Color := Fin 6
abbrev TripleWord := Fin 3 → Color

def hit {α : Type*} [DecidableEq α] (x y : α) : ℤ := if x = y then 1 else 0

def hits (rows : Row → TripleWord) (x : TripleWord) (r : Row) : ℤ :=
  ∑ i, hit (rows r i) (x i)

def realizes (rows : Row → TripleWord) (v : Row → ℤ) : Prop :=
  ∃ x y : TripleWord, ∀ r, hits rows x r - hits rows y r = v r

private def fiber (d : Row → Color) (c : Color) := univ.filter (d · = c)

private def colorsOfSize (d : Row → Color) (k : ℕ) := univ.filter fun c => (fiber d c).card = k

private theorem fiber_bound (d : Row → Color) :
    3 ≤ 2 * (colorsOfSize d 0).card + (colorsOfSize d 1).card := by
  let n := fun c => (fiber d c).card
  have htotal : ∑ c, n c = 9 := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset Row))
      (t := (univ : Finset Color)) (f := d) (fun _ _ => mem_univ _)
    simpa [n, fiber] using h.symm
  have hpoint (c : Color) : 2 ≤ n c + 2 * (if n c = 0 then 1 else 0) + (if n c = 1 then 1 else 0) := by
    split_ifs <;> omega
  have h := sum_le_sum (s := (univ : Finset Color)) (fun c _ => hpoint c)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, htotal] at h
  have hh : 12 ≤ 9 + 2 * (∑ c, if n c = 0 then 1 else 0) +
      (∑ c, if n c = 1 then 1 else 0) := by simpa using h
  have hh' : 3 ≤ 2 * (∑ c, if n c = 0 then 1 else 0) +
      (∑ c, if n c = 1 then 1 else 0) := by omega
  simpa [n, colorsOfSize, sum_boole] using hh'

private theorem empty_hit {d : Row → Color} {c : Color} (h : c ∈ colorsOfSize d 0) (r : Row) :
    hit (d r) c = 0 := by
  have he := card_eq_zero.mp (mem_filter.mp h).2
  have hn : d r ≠ c := by
    intro hr
    have : r ∈ fiber d c := mem_filter.mpr ⟨mem_univ _, hr⟩
    simp [he] at this
  simp [hit, hn]

private theorem single_hit {d : Row → Color} {c : Color} (h : c ∈ colorsOfSize d 1) :
    ∃ p : Row, d p = c ∧ ∀ r, hit (d r) c = hit r p := by
  obtain ⟨p, hp⟩ := card_eq_one.mp (mem_filter.mp h).2
  have he (r : Row) : d r = c ↔ r = p := by
    calc
      _ ↔ r ∈ fiber d c := by simp [fiber]
      _ ↔ _ := by simp [hp]
  exact ⟨p, (he p).2 rfl, fun r => by simp only [hit, he r]⟩

/-- If all single-row changes and at least one pair difference from every
triple of rows occur in the first three coordinates, no fourth coordinate
can distinguish all words. -/
theorem no_fourth (rows : Row → TripleWord) (d : Row → Color)
    (units : ∀ p, realizes rows (fun r => hit r p))
    (pairs : ∀ p q s, p ≠ q → p ≠ s → q ≠ s →
      realizes rows (fun r => hit r p - hit r q) ∨
      realizes rows (fun r => hit r p - hit r s) ∨
      realizes rows (fun r => hit r q - hit r s)) :
    ¬ Function.Injective (fun w : TripleWord × Color =>
      fun r => hits rows w.1 r + hit (d r) w.2) := by
  intro injective
  have stops (a b : Color) (hab : a ≠ b)
      (diff : realizes rows (fun r => hit (d r) b - hit (d r) a)) : False := by
    obtain ⟨x, y, h⟩ := diff
    have eq := injective (a₁ := (x,a)) (a₂ := (y,b)) (funext fun r => by
      change hits rows x r + hit (d r) a = hits rows y r + hit (d r) b
      linarith [h r])
    exact hab (congrArg Prod.snd eq)
  have at_most_one : (colorsOfSize d 0).card ≤ 1 := by
    by_contra! h
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp h
    apply stops a b hab
    exact ⟨fun _ => 0, fun _ => 0, fun r => by simp [empty_hit ha r, empty_hit hb r]⟩
  have none : (colorsOfSize d 0).card = 0 := by
    by_contra hn
    have hb := fiber_bound d
    have hs : 0 < (colorsOfSize d 1).card := by omega
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨b,hb'⟩ := card_pos.mp hs
    obtain ⟨p,hp,hitp⟩ := single_hit hb'
    have hab : a ≠ b := by
      intro h
      have h0 : (fiber d a).card = 0 := (mem_filter.mp ha).2
      have h1 : (fiber d b).card = 1 := (mem_filter.mp hb').2
      rw [← h] at h1
      exact Nat.zero_ne_one (h0.symm.trans h1)
    apply stops a b hab
    simpa only [hitp, empty_hit ha, sub_zero] using units p
  have hb := fiber_bound d
  have hs : 2 < (colorsOfSize d 1).card := by omega
  obtain ⟨a,b,c,ha,hb',hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hs
  obtain ⟨p,hp,hitp⟩ := single_hit ha
  obtain ⟨q,hq,hitq⟩ := single_hit hb'
  obtain ⟨s,hs',hits'⟩ := single_hit hc
  obtain pq | ps | qs := pairs p q s
    (fun h => hab (hp.symm.trans ((congrArg d h).trans hq)))
    (fun h => hac (hp.symm.trans ((congrArg d h).trans hs')))
    (fun h => hbc (hq.symm.trans ((congrArg d h).trans hs')))
  · exact stops b a hab.symm (by simpa only [hitp, hitq] using pq)
  · exact stops c a hac.symm (by simpa only [hitp, hits'] using ps)
  · exact stops c b hbc.symm (by simpa only [hitq, hits'] using qs)

abbrev FullWord := Fin 4 → Color

private theorem distance_and_hits (x y : FullWord) :
    (hammingDist x y : ℤ) + (∑ i, hit (y i) (x i)) = 4 := by
  have hcount : (hammingDist x y : ℤ) = ∑ i, if x i ≠ y i then (1 : ℤ) else 0 := by
    simp only [hammingDist, sum_boole]
  rw [hcount, ← sum_add_distrib]
  calc
    _ = ∑ _ : Fin 4, (1 : ℤ) := by
      apply sum_congr rfl
      intro i _
      by_cases h : x i = y i <;> simp [hit, h, Ne.symm]
    _ = 4 := by simp

def splitHits (R : Row → FullWord) (w : TripleWord × Color) (r : Row) : ℤ :=
  hits (fun j i => R j i.castSucc) w.1 r + hit (R r (Fin.last 3)) w.2

private theorem full_distance_and_hits (R : Row → FullWord) (w : TripleWord × Color) (r : Row) :
    (hammingDist (Fin.snoc w.1 w.2) (R r) : ℤ) + splitHits R w r = 4 := by
  simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hits, splitHits] using
    distance_and_hits (Fin.snoc w.1 w.2) (R r)

/-- The finite census only needs to consider three-coordinate arrays which
already separate all 216 words. -/
def Census : Prop := ∀ rows : Row → TripleWord, Function.Injective (hits rows) →
  (∀ p, realizes rows (fun r => hit r p)) ∧
  ∀ p q s, p ≠ q → p ≠ s → q ≠ s →
    realizes rows (fun r => hit r p - hit r q) ∨
    realizes rows (fun r => hit r p - hit r s) ∨
    realizes rows (fun r => hit r q - hit r s)

theorem no_nine_rows_of (R : Row → FullWord)
    (census : let rows := fun (r : Row) (i : Fin 3) => R r i.castSucc
      Function.Injective (hits rows) →
      (∀ p, realizes rows (fun r => hit r p)) ∧
      ∀ p q s, p ≠ q → p ≠ s → q ≠ s →
        realizes rows (fun r => hit r p - hit r q) ∨
        realizes rows (fun r => hit r p - hit r s) ∨
        realizes rows (fun r => hit r q - hit r s)) :
    ¬ Function.Injective (fun w : FullWord => fun r => hammingDist w (R r)) := by
  intro hfull
  have splitInjective : Function.Injective (splitHits R) := by
    intro x y hxy
    have h := hfull (a₁ := Fin.snoc x.1 x.2) (a₂ := Fin.snoc y.1 y.2) (funext fun r => by
      have hx := full_distance_and_hits R x r
      have hy := full_distance_and_hits R y r
      have hh := congrFun hxy r
      change hammingDist (Fin.snoc x.1 x.2) (R r) = hammingDist (Fin.snoc y.1 y.2) (R r)
      omega)
    apply Prod.ext
    · exact funext fun i => by simpa using congrFun h i.castSucc
    · simpa only [Fin.snoc_last] using congrFun h (Fin.last 3)
  let rows := fun r (i : Fin 3) => R r i.castSucc
  have hthree : Function.Injective (hits rows) := by
    intro x y hxy
    have eq := splitInjective (a₁ := (x,0)) (a₂ := (y,0)) (funext fun r => by
      exact congrArg (· + hit (R r (Fin.last 3)) 0) (congrFun hxy r))
    exact congrArg Prod.fst eq
  obtain ⟨units, pairs⟩ := census hthree
  exact no_fourth rows (fun r => R r (Fin.last 3)) units pairs splitInjective

theorem no_nine_rows (census : Census) (R : Row → FullWord) :
    ¬ Function.Injective (fun w : FullWord => fun r => hammingDist w (R r)) :=
  no_nine_rows_of R (census _)

theorem lower_bound_of_census (census : Census) (S : Finset FullWord)
    (separates : Function.Injective (fun w : FullWord => fun s : S => hammingDist w s.val)) :
    10 ≤ S.card := by
  classical
  by_contra! h
  obtain ⟨T,hST,hT⟩ := Finset.exists_superset_card_eq (s := S) (n := 9) (by omega)
    (by norm_num [FullWord, Color, Fintype.card_fun])
  let e : Fin 9 ≃ T := (Fintype.equivFinOfCardEq (show Fintype.card T = 9 by simpa using hT)).symm
  apply no_nine_rows census (fun r => (e r).val)
  intro x y hxy
  apply separates
  funext s
  obtain ⟨r,hr⟩ := e.surjective (⟨s.val,hST s.prop⟩ : T)
  simpa only [hr] using congrFun hxy r

end HammingExtension

namespace HammingExtension

open Finset

def natHits (rows : Row → TripleWord) (x : TripleWord) (r : Row) : ℕ :=
  ∑ i, if rows r i = x i then 1 else 0

private theorem natHits_cast (rows : Row → TripleWord) (x : TripleWord) (r : Row) :
    (natHits rows x r : ℤ) = hits rows x r := by
  simp only [natHits, hits, hit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem natHits_le (rows : Row → TripleWord) (x : TripleWord) (r : Row) : natHits rows x r ≤ 3 := by
  have h := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ =>
    show (if rows r i = x i then 1 else 0 : ℕ) ≤ 1 by split <;> decide)
  simpa only [natHits, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h

def encode {n : ℕ} (d : Fin n → ℕ) := ∑ i, d i * 5^i.val

private theorem encode_succ {n : ℕ} (d : Fin (n+1) → ℕ) :
    encode d = d 0 + 5 * encode (fun i => d i.succ) := by
  rw [encode, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  rw [encode, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem encode_unique {n : ℕ} {a b : Fin n → ℕ} (ha : ∀ i, a i < 5)
    (hb : ∀ i, b i < 5) (he : encode a = encode b) : a = b := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    rw [encode_succ a, encode_succ b] at he
    have a0 := ha 0
    have b0 := hb 0
    have h0 : a 0 = b 0 := by omega
    have htail : encode (fun i => a i.succ) = encode (fun i => b i.succ) := by omega
    have ht := ih (fun i => ha i.succ) (fun i => hb i.succ) htail
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

private def marker (p r : Row) : ℕ := if r = p then 1 else 0

private theorem add_marker (d : Row → ℕ) (p : Row) :
    encode (fun r => d r + marker p r) = encode d + 5 ^ p.val := by
  simp [encode, marker, add_mul, sum_add_distrib, ite_mul]

private theorem marked_lt (rows : Row → TripleWord) (x : TripleWord) (p r : Row) :
    natHits rows x r + marker p r < 5 := by
  have := natHits_le rows x r
  unfold marker
  split <;> omega

def key (rows : Row → TripleWord) (x : TripleWord) : ℕ := encode (natHits rows x)

theorem hits_eq_of_key_eq {rows : Row → TripleWord} {x y : TripleWord} (h : key rows x = key rows y) :
    hits rows x = hits rows y := by
  have hc := encode_unique (fun i => Nat.lt_succ_of_le (Nat.le_succ_of_le (natHits_le rows x i)))
    (fun i => Nat.lt_succ_of_le (Nat.le_succ_of_le (natHits_le rows y i))) h
  funext i
  rw [← natHits_cast, ← natHits_cast, congrFun hc i]

theorem unit_of_key {rows : Row → TripleWord} {x y : TripleWord} {p : Row}
    (h : key rows x = key rows y + 5 ^ p.val) : realizes rows (fun r => hit r p) := by
  have he : encode (natHits rows x) = encode (fun r => natHits rows y r + marker p r) := by
    rw [add_marker]; exact h
  have hc := encode_unique (fun i => Nat.lt_succ_of_le (Nat.le_succ_of_le (natHits_le rows x i)))
    (marked_lt rows y p) he
  refine ⟨x, y, fun r => ?_⟩
  have hi := congrArg (fun n : ℕ => (n : ℤ)) (congrFun hc r)
  simp only [Nat.cast_add, natHits_cast] at hi
  by_cases hr : r = p <;> simp [marker, hit, hr] at hi ⊢ <;> omega

theorem pair_of_key {rows : Row → TripleWord} {x y : TripleWord} {p q : Row}
    (h : key rows x + 5 ^ q.val = key rows y + 5 ^ p.val) :
    realizes rows (fun r => hit r p - hit r q) := by
  have he : encode (fun r => natHits rows x r + marker q r) =
      encode (fun r => natHits rows y r + marker p r) := by rw [add_marker, add_marker]; exact h
  have hc := encode_unique (marked_lt rows x q) (marked_lt rows y p) he
  refine ⟨x, y, fun r => ?_⟩
  have hi := congrArg (fun n : ℕ => (n : ℤ)) (congrFun hc r)
  simp only [Nat.cast_add, natHits_cast] at hi
  by_cases hp : r = p <;> by_cases hq : r = q <;> simp [marker, hit, hp, hq] at hi ⊢ <;> omega

end HammingExtension

namespace HammingExtension

def edge (rows : Row → TripleWord) (i j : Row) : Prop :=
  realizes rows (fun r => hit r i - hit r j)

private theorem edge_symm {rows : Row → TripleWord} {i j : Row}
    (h : edge rows i j) : edge rows j i := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨y, x, fun r => by linarith [h r]⟩

theorem triangles_of_sorted {rows : Row → TripleWord}
    (h : ∀ i j k, i < j → j < k → edge rows i j ∨ edge rows i k ∨ edge rows j k)
    (i j k : Row) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    edge rows i j ∨ edge rows i k ∨ edge rows j k := by
  by_contra! hn
  have nji : ¬ edge rows j i := fun he => hn.1 (edge_symm he)
  have nki : ¬ edge rows k i := fun he => hn.2.1 (edge_symm he)
  have nkj : ¬ edge rows k j := fun he => hn.2.2 (edge_symm he)
  rcases lt_or_gt_of_ne hij with a | a
  · rcases lt_or_gt_of_ne hjk with b | b
    · exact (h i j k a b).elim hn.1 (Or.elim · hn.2.1 hn.2.2)
    · rcases lt_or_gt_of_ne hik with c | c
      · exact (h i k j c b).elim hn.2.1 (Or.elim · hn.1 nkj)
      · exact (h k i j c a).elim nki (Or.elim · nkj hn.1)
  · rcases lt_or_gt_of_ne hik with c | c
    · exact (h j i k a c).elim nji (Or.elim · hn.2.2 hn.2.1)
    · rcases lt_or_gt_of_ne hjk with b | b
      · exact (h j k i b c).elim hn.2.2 (Or.elim · nji nki)
      · exact (h k j i b a).elim nkj (Or.elim · nki nji)

end HammingExtension

namespace HammingExtension

/-- The numeric checker must exhibit two different three-letter words,
including when the requested difference is zero. -/
def keyWitness (rows : Row → TripleWord) (t : ℤ) : Prop :=
  ∃ x y : TripleWord, x ≠ y ∧ (key rows x : ℤ) - (key rows y : ℤ) = t

theorem criteria_of_key_witnesses {rows : Row → TripleWord} {W : ℤ → Prop}
    (sound : ∀ t, W t → keyWitness rows t) (inj : Function.Injective (hits rows))
    (cases : W 0 ∨ (∀ i : Row, W (5^i.val)) ∧
      ∀ i j k : Row, i < j → j < k →
        W (5^i.val - 5^j.val) ∨ W (5^i.val - 5^k.val) ∨ W (5^j.val - 5^k.val)) :
    (∀ i, realizes rows (fun r => hit r i)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        edge rows i j ∨ edge rows i k ∨ edge rows j k := by
  rcases cases with h0 | ⟨hunit, htri⟩
  · obtain ⟨x, y, hxy, he⟩ := sound 0 h0
    have hnat : key rows x = key rows y := by omega
    exact (hxy (inj (hits_eq_of_key_eq hnat))).elim
  have pair {i j : Row} (h : W (5^i.val - 5^j.val)) : edge rows i j := by
    obtain ⟨x, y, _, he⟩ := sound _ h
    apply pair_of_key (x := x) (y := y)
    have he' : (key rows x : ℤ) + (5 : ℤ)^j.val = (key rows y : ℤ) + (5 : ℤ)^i.val := by omega
    exact_mod_cast he'
  constructor
  · intro i
    obtain ⟨x, y, _, he⟩ := sound _ (hunit i)
    apply unit_of_key (x := x) (y := y)
    have he' : (key rows x : ℤ) = (key rows y : ℤ) + (5 : ℤ)^i.val := by omega
    exact_mod_cast he'
  · apply triangles_of_sorted
    intro i j k hij hjk
    exact (htri i j k hij hjk).imp pair (Or.imp pair pair)

end HammingExtension

namespace HammingNormalization

open OMA.S_mo_514640

abbrev Column := Fin 9 → Fin 6

/-- Unused symbols follow the nine actual rows in their original numeric order. -/
private def symbolAt (col : Column) (r : ℕ) : Fin 6 :=
  if h : r < 9 then col ⟨r, h⟩ else Fin.ofNat 6 (r - 9)

private theorem occurs (col : Column) (a : Fin 6) : ∃ r, symbolAt col r = a := by
  refine ⟨9 + a.val, ?_⟩
  apply Fin.ext
  simp [symbolAt]

private noncomputable def firstRow (col : Column) (a : Fin 6) : ℕ :=
  Nat.find (occurs col a)

private lemma firstRow_spec (col : Column) (a : Fin 6) :
    symbolAt col (firstRow col a) = a := Nat.find_spec (occurs col a)

private lemma firstRow_le (col : Column) (r : Fin 9) :
    firstRow col (col r) ≤ r.val :=
  Nat.find_min' (occurs col (col r)) (by simp [symbolAt, r.isLt])

private lemma firstRow_injective (col : Column) : Function.Injective (firstRow col) := by
  intro a b hab
  simpa only [firstRow_spec] using congrArg (symbolAt col) hab

private noncomputable def earlier (col : Column) (a : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun b => firstRow col b < firstRow col a

private lemma earlier_card_lt (col : Column) (a : Fin 6) : (earlier col a).card < 6 := by
  have h : earlier col a ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨a, Finset.mem_univ _, by simp [earlier]⟩
  simpa using Finset.card_lt_card h

private noncomputable def position (col : Column) (a : Fin 6) : Fin 6 :=
  ⟨(earlier col a).card, earlier_card_lt col a⟩

private lemma position_lt (col : Column) {a b : Fin 6} (h : firstRow col a < firstRow col b) :
    position col a < position col b := by
  change (earlier col a).card < (earlier col b).card
  apply Finset.card_lt_card
  have hs : earlier col a ⊆ earlier col b := by
    intro z hz
    simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
  exact (Finset.ssubset_iff_of_subset hs).2
    ⟨a, by simpa [earlier] using h, by simp [earlier]⟩

private lemma position_injective (col : Column) : Function.Injective (position col) := by
  intro a b hab
  rcases lt_trichotomy (firstRow col a) (firstRow col b) with h | h | h
  · exact ((position_lt col h).ne hab).elim
  · exact firstRow_injective col h
  · exact ((position_lt col h).ne hab.symm).elim

/-- Rename the six symbols in order of first occurrence, completing the unused suffix. -/
noncomputable def renumber (col : Column) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective _ (position_injective col).bijective_of_finite

lemma smaller_appeared (col : Column) (i : Fin 9) (b : Fin 6)
    (hb : b < renumber col (col i)) :
    ∃ j : Fin 9, j < i ∧ renumber col (col j) = b := by
  obtain ⟨a, rfl⟩ := (renumber col).surjective b
  have hfirst : firstRow col a < firstRow col (col i) := by
    rcases lt_trichotomy (firstRow col a) (firstRow col (col i)) with h | h | h
    · exact h
    · exact (hb.ne (congrArg (renumber col) (firstRow_injective col h))).elim
    · exact (not_lt_of_gt (position_lt col h) hb).elim
  have hlt := hfirst.trans_le (firstRow_le col i)
  have hn := hlt.trans i.isLt
  refine ⟨⟨firstRow col a, hn⟩, hlt, congrArg (renumber col) ?_⟩
  simpa [symbolAt, hn] using firstRow_spec col a

def prefixMax (col : Column) (i : Fin 9) : ℕ :=
  (Finset.univ.filter fun r : Fin 9 => r < i).sup fun r => (col r).val

def IsRGS (col : Column) : Prop :=
  col 0 = 0 ∧ ∀ i : Fin 9, (col i).val ≤ 1 + prefixMax col i

theorem renumber_isRGS (col : Column) : IsRGS (fun i => renumber col (col i)) := by
  constructor
  · by_contra hn
    have h : (0 : Fin 6) < renumber col (col 0) := by
      apply lt_of_le_of_ne (Fin.zero_le _)
      exact Ne.symm hn
    obtain ⟨j, hj, _⟩ := smaller_appeared col 0 0 h
    exact (not_lt_of_ge (Fin.zero_le j)) hj
  · intro i
    let a := renumber col (col i)
    change a.val ≤ 1 + _
    by_cases ha : a.val = 0
    · omega
    let b : Fin 6 := ⟨a.val - 1, by have := a.isLt; omega⟩
    have hb : b < a := by change a.val - 1 < a.val; omega
    obtain ⟨j, hj, hjb⟩ := smaller_appeared col i b hb
    have hmax : (renumber col (col j)).val ≤ prefixMax (fun k => renumber col (col k)) i :=
      Finset.le_sup (f := fun k : Fin 9 => (renumber col (col k)).val)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    rw [hjb] at hmax
    change a.val - 1 ≤ _ at hmax
    omega

private def rowsBefore (n : ℕ) : Finset (Fin 9) :=
  Finset.univ.filter fun i : Fin 9 => i.val < n

private lemma rowsBefore_succ (i : Fin 9) :
    rowsBefore (i.val + 1) = insert i (rowsBefore i.val) := by
  ext j
  simp only [rowsBefore, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Fin.ext_iff]
  omega

private lemma rowsBefore_zero : rowsBefore 0 = ∅ := by ext i; simp [rowsBefore]

private lemma rowsBefore_nine : rowsBefore 9 = Finset.univ := by
  ext i
  simp [rowsBefore]

private def used (col : Column) (n : ℕ) : ℕ :=
  (rowsBefore n).sup fun i => (col i).val + 1

private def prefixCode (col : Column) (n : ℕ) : ℕ :=
  ∑ i ∈ rowsBefore n, (col i).val * 8 ^ i.val

def colCode (col : Column) : ℕ := ∑ i : Fin 9, (col i).val * 8 ^ i.val

private lemma used_succ (col : Column) (i : Fin 9) :
    used col (i.val + 1) = max (used col i.val) ((col i).val + 1) := by
  simp [used, rowsBefore_succ, max_comm]

private lemma prefixCode_succ (col : Column) (i : Fin 9) :
    prefixCode col (i.val + 1) = prefixCode col i.val + (col i).val * 8 ^ i.val := by
  have h : i ∉ rowsBefore i.val := by simp [rowsBefore]
  simp [prefixCode, rowsBefore_succ, h, add_comm]

private lemma color_le_used (col : Column) (h : IsRGS col) (i : Fin 9) :
    (col i).val ≤ used col i.val := by
  by_cases h0 : i = 0
  · subst i
    simp [h.1]
  have hi : 0 < i.val := by
    by_contra! he
    exact h0 (Fin.ext (by simpa using he))
  have hne : (rowsBefore i.val).Nonempty := ⟨0, by simpa [rowsBefore] using hi⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (rowsBefore i.val) hne
    (fun r => (col r).val)
  have hv : (col j).val + 1 ≤ used col i.val := Finset.le_sup
    (f := fun r => (col r).val + 1) hj
  have hstep := h.2 i
  change (col i).val ≤ 1 + (rowsBefore i.val).sup (fun r => (col r).val) at hstep
  omega

/-- Depth-first enumeration. Existing colors precede the new color, and only
columns using at least five colors reach the output. -/
def extendCols : (remaining usedColors code place : ℕ) → List ℕ
  | 0, u, code, _ => if 5 ≤ u then [code] else []
  | remaining + 1, u, code, place =>
    (List.range (min u 5 + 1)).flatMap fun a =>
      extendCols remaining (max u (a + 1)) (code + a * place) (place * 8)

def colCodes : List ℕ := extendCols 9 0 0 1

private lemma visit (col : Column) (h : IsRGS col) (h5 : 5 ≤ used col 9) :
    ∀ n k : ℕ, k + n = 9 →
      colCode col ∈ extendCols n (used col k) (prefixCode col k) (8 ^ k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk' : k = 9 := by omega
    subst k
    simp [extendCols, h5, prefixCode, rowsBefore_nine, colCode]
  | succ n ih =>
    intro k hk
    let i : Fin 9 := ⟨k, by omega⟩
    have hc := color_le_used col h i
    have hl := (col i).isLt
    apply List.mem_flatMap.mpr
    refine ⟨(col i).val, List.mem_range.mpr ?_, ?_⟩
    · change (col i).val < min (used col i.val) 5 + 1
      omega
    · change colCode col ∈ extendCols n (max (used col i.val) ((col i).val + 1))
          (prefixCode col i.val + (col i).val * 8 ^ i.val) (8 ^ i.val * 8)
      rw [← used_succ, ← prefixCode_succ, ← pow_succ]
      exact ih (k + 1) (by omega)

theorem mem_colCodes (col : Column) (h : IsRGS col)
    (hcolors : 5 ≤ (Finset.univ.image col).card) : colCode col ∈ colCodes := by
  have h5 : 5 ≤ used col 9 := by
    by_contra! hbad
    let small := Finset.univ.filter (fun a : Fin 6 => a.val < 4)
    have hcard : small.card = 4 := by decide
    have hsub : Finset.univ.image col ⊆ small := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      have hi : i ∈ rowsBefore 9 := by simp [rowsBefore_nine]
      have hle : (col i).val + 1 ≤ used col 9 :=
        Finset.le_sup (f := fun r => (col r).val + 1) hi
      have hlt : (col i).val < 4 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have := Finset.card_le_card hsub
    omega
  simpa [colCodes, used, prefixCode, rowsBefore_zero] using visit col h h5 9 0 rfl

theorem rename_card (col : Column) (e : Equiv.Perm (Fin 6)) :
    (Finset.univ.image fun i => e (col i)).card = (Finset.univ.image col).card := by
  change (Finset.univ.image ((⇑e) ∘ col)).card = _
  rw [← Finset.image_image]
  exact Finset.card_image_of_injective _ e.injective

end HammingNormalization

namespace HammingNormalization

/-- Extract the entry at a fixed row from the nine-digit octal column code. -/
theorem colCode_digit (col : Column) (r : Fin 9) :
    colCode col / 8 ^ r.val % 8 = (col r).val := by
  have h0 := (col 0).isLt
  have h1 := (col 1).isLt
  have h2 := (col 2).isLt
  have h3 := (col 3).isLt
  have h4 := (col 4).isLt
  have h5 := (col 5).isLt
  have h6 := (col 6).isLt
  have h7 := (col 7).isLt
  have h8 := (col 8).isLt
  have desc : colCode col = (col 0).val + (col 1).val * 8 + (col 2).val * 64 + (col 3).val * 512 + (col 4).val * 4096 + (col 5).val * 32768 + (col 6).val * 262144 + (col 7).val * 2097152 + (col 8).val * 16777216 := by
    norm_num [colCode, Fin.sum_univ_succ]
    ring_nf
    rfl
  rw [desc]
  fin_cases r
  · change _ / 1 % 8 = (col 0).val
    omega
  · change _ / 8 % 8 = (col 1).val
    omega
  · change _ / 64 % 8 = (col 2).val
    omega
  · change _ / 512 % 8 = (col 3).val
    omega
  · change _ / 4096 % 8 = (col 4).val
    omega
  · change _ / 32768 % 8 = (col 5).val
    omega
  · change _ / 262144 % 8 = (col 6).val
    omega
  · change _ / 2097152 % 8 = (col 7).val
    omega
  · change _ / 16777216 % 8 = (col 8).val
    omega

end HammingNormalization

namespace HammingSymmetry

open HammingExtension

def CensusAt (rows : Row → TripleWord) : Prop :=
  Function.Injective (hits rows) →
    (∀ a, realizes rows (fun r => hit r a)) ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      realizes rows (fun r => hit r a - hit r b) ∨
      realizes rows (fun r => hit r a - hit r c) ∨
      realizes rows (fun r => hit r b - hit r c)

/-- The census depends only on the row orbit and the three column partitions. -/
theorem censusAt_transport {rows rows' : Row → TripleWord}
    (p : Equiv.Perm Row) (χ : Fin 3 → Equiv.Perm Color)
    (h : ∀ r j, rows (p r) j = χ j (rows' r j)) (hsource : CensusAt rows') :
    CensusAt rows := by
  let rename : TripleWord ≃ TripleWord := Equiv.piCongrRight χ
  have move (x : TripleWord) (r : Row) :
      hits rows (rename x) (p r) = hits rows' x r := by
    simp [hits, hit, rename, h]
  have rowHit (r a : Row) : hit (p r) a = hit r (p.symm a) := by
    simp [hit, p.eq_symm_apply]
  have push (v : Row → ℤ) (hv : realizes rows' (fun r => v (p r))) :
      realizes rows v := by
    obtain ⟨x,y,hxy⟩ := hv
    refine ⟨rename x, rename y, ?_⟩
    intro s
    obtain ⟨r,rfl⟩ := p.surjective s
    simpa only [move] using hxy r
  intro hsep
  have hinj : Function.Injective (hits rows') := by
    intro x y hxy
    apply rename.injective
    apply hsep
    funext s
    obtain ⟨r,rfl⟩ := p.surjective s
    simpa only [move] using congrFun hxy r
  obtain ⟨units,pairs⟩ := hsource hinj
  constructor
  · intro a
    apply push
    simpa only [rowHit] using units (p.symm a)
  · intro a b c hab hac hbc
    obtain ab | ac | bc := pairs (p.symm a) (p.symm b) (p.symm c)
      (fun e => hab (p.symm.injective e)) (fun e => hac (p.symm.injective e))
      (fun e => hbc (p.symm.injective e))
    · left
      apply push
      simpa only [rowHit] using ab
    · right; left
      apply push
      simpa only [rowHit] using ac
    · right; right
      apply push
      simpa only [rowHit] using bc

theorem five_colors (rows : Row → TripleWord) (hsep : Function.Injective (hits rows))
    (c : Fin 3) : 5 ≤ (Finset.univ.image (fun r => rows r c)).card := by
  classical
  let seen := Finset.univ.image (fun r => rows r c)
  change 5 ≤ seen.card
  by_contra! hbad
  have hsmall : 1 < (Finset.univ \ seen).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hs : (Finset.univ : Finset Color).card = 6 := by simp [Color]
    omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hsmall
  have hna : ∀ r, rows r c ≠ a := by
    intro r heq
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, heq⟩)
  have hnb : ∀ r, rows r c ≠ b := by
    intro r heq
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, heq⟩)
  let fromColor (a : Color) : TripleWord := fun d => if d = c then a else 0
  have heq : hits rows (fromColor a) = hits rows (fromColor b) := by
    funext r
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = c
    · subst j
      simp [fromColor, hit, hna r, hnb r]
    · simp [fromColor, hit, h]
  exact hne (by simpa [fromColor] using congrFun (hsep heq) c)

end HammingSymmetry

namespace HammingOrbit

abbrev Row := Fin 9
abbrev Color := Fin 6
abbrev Column := Row → Color

/-- Read a fixed-width digit from a certificate or a restricted-growth word. -/
def digit (bits code i : Nat) : Nat := (code >>> (bits * i)) % (2 ^ bits)

def symbol (label i : Nat) : Nat := digit 3 label i % 6

def decode (label : Nat) (r : Row) : Color := Fin.ofNat 6 (symbol label r.val)

def pairHits (a b : Column) (w : Color × Color) (r : Row) : Nat :=
  (if a r = w.1 then 1 else 0) + (if b r = w.2 then 1 else 0)

def separates (a b : Column) : Prop := Function.Injective (pairHits a b)

def getPerm (w n code i : Nat) : Nat := digit w code i % n

def checkPerm (w n f g : Nat) : Bool :=
  (List.range n).all fun i => getPerm w n g (getPerm w n f i) == i

noncomputable def asPerm (w n f g : Nat) [NeZero n] (h : checkPerm w n f g = true) :
    Equiv.Perm (Fin n) :=
  let fn (c : Nat) (i : Fin n) := Fin.ofNat n (digit w c i.val)
  have inv : Function.LeftInverse (fn g) (fn f) := by
    intro i
    apply Fin.ext
    exact eq_of_beq ((List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt))
  Equiv.ofBijective (fn f) inv.injective.bijective_of_finite

@[simp] theorem val_asPerm (w n f g : Nat) [NeZero n] (h : checkPerm w n f g = true)
    (i : Fin n) : (asPerm w n f g h i).val = getPerm w n f i.val := rfl

def matchColumn (src dst p e : Nat) : Bool :=
  (List.range 9).all fun i =>
    getPerm 3 6 e (symbol src (getPerm 4 9 p i)) == symbol dst i

theorem matchColumn_sound {src dst p q e f : Nat} (hp : checkPerm 4 9 p q = true)
    (he : checkPerm 3 6 e f = true) (h : matchColumn src dst p e = true) :
    ∀ r : Row, asPerm 3 6 e f he (decode src (asPerm 4 9 p q hp r)) = decode dst r := by
  intro r
  apply Fin.ext
  simpa [decode, symbol, getPerm, Nat.mod_mod, val_asPerm] using
    eq_of_beq ((List.all_eq_true.mp h) r.val (List.mem_range.mpr r.isLt))

def collision (a b x y : Nat) : Bool :=
  x < 36 && y < 36 && x != y && (List.range 9).all fun r =>
    ((if symbol a r = x / 6 then 1 else 0) + (if symbol b r = x % 6 then 1 else 0) : Nat) ==
    ((if symbol a r = y / 6 then 1 else 0) + (if symbol b r = y % 6 then 1 else 0) : Nat)

theorem collision_sound {a b x y : Nat} (h : collision a b x y = true) :
    ¬ separates (decode a) (decode b) := by
  simp only [collision, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hx,hy⟩,hne⟩, heq⟩ := h
  let cx : Color × Color := (⟨x / 6, by omega⟩, ⟨x % 6, Nat.mod_lt _ (by decide)⟩)
  let cy : Color × Color := (⟨y / 6, by omega⟩, ⟨y % 6, Nat.mod_lt _ (by decide)⟩)
  intro inj
  have hw : pairHits (decode a) (decode b) cx = pairHits (decode a) (decode b) cy := by
    funext r
    have hv := eq_of_beq ((List.all_eq_true.mp heq) r.val (List.mem_range.mpr r.isLt))
    have tr (code : Nat) (k : Color) :
        (if decode code r = k then 1 else 0 : Nat) = (if symbol code r.val = k.val then 1 else 0 : Nat) := by
      have hd : (decode code r).val = symbol code r.val := by simp [decode, symbol]
      by_cases hk : symbol code r.val = k.val
      · have he : decode code r = k := Fin.ext (hd.trans hk)
        simp [he, hk]
      · have he : decode code r ≠ k := fun h => hk (hd.symm.trans (congrArg Fin.val h))
        simp [he, hk]
    unfold pairHits
    simp only [tr]
    exact hv
  have hxy : cx = cy := inj hw
  have h₁ := congrArg (fun z : Color × Color => z.1.val) hxy
  have h₂ := congrArg (fun z : Color × Color => z.2.val) hxy
  change x / 6 = y / 6 at h₁
  change x % 6 = y % 6 at h₂
  omega

/-- Permuting rows and independently renaming colors preserves a distinguishing pair. -/
theorem separates_transport {a b c d : Column} (p : Equiv.Perm Row)
    (e f : Equiv.Perm Color) (ha : ∀ r, e (a (p r)) = c r)
    (hb : ∀ r, f (b (p r)) = d r) (h : separates a b) : separates c d := by
  intro x y hxy
  have move (w : Color × Color) (r : Row) :
      pairHits a b (e.symm w.1, f.symm w.2) (p r) = pairHits c d w r := by
    simp [pairHits, ← ha, ← hb, e.eq_symm_apply, f.eq_symm_apply]
  have heq : (e.symm x.1, f.symm x.2) = (e.symm y.1, f.symm y.2) := by
    apply h
    funext r
    obtain ⟨s,rfl⟩ := p.surjective r
    rw [move,move]
    exact congrFun hxy s
  exact Prod.ext (e.symm.injective (congrArg Prod.fst heq)) (f.symm.injective (congrArg Prod.snd heq))

def chunk (P : Nat → Bool) (start len : Nat) : Bool :=
  (List.range len).all (fun offset => P (start + offset))

theorem of_chunk {P : Nat → Bool} {start len j : Nat}
    (h : chunk P start len = true) (lo : start ≤ j) (hi : j < start + len) : P j = true := by
  have q := (List.all_eq_true.mp h) (j-start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using q

end HammingOrbit

namespace HammingRank
def waysTable : Nat := 0x99c60099c6004ae30017baa10581a100ff4800257d19a10019a1000c508003ce0b00d9cb00257d0005240445800445800202c00099190020590005240000a100b64000b6400053200017530004830000a1000010001e60001e60000d3000036100009100001000000100051000051000020800007300000f0000010000000000d80000d800004c00000d00000100000000000000002400002400000a000001000000000000000000000006000006000001000000000000000000000000000001000001000000000000000000000000000000
end HammingRank

namespace HammingRank

private def ways (remaining used : Nat) : Nat :=
  (waysTable >>> (24*(7*remaining+used))) % 16777216

private def encodeStep (label : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | remaining+1, pos, used, acc =>
    let color := (label >>> (3*pos)) % 8
    encodeStep label remaining (pos+1) (max used (color+1))
      (acc + color*ways remaining used)

/-- Ranks a restricted-growth column in the left-to-right DFS enumeration. -/
def rank (label : Nat) : Nat := encodeStep label 9 0 0 0

private def decodeStep : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | remaining+1, pos, used, j, acc =>
    let block := ways remaining used
    if j < used*block then
      decodeStep remaining (pos+1) used (j % block) (acc + ((j/block) <<< (3*pos)))
    else
      decodeStep remaining (pos+1) (used+1) (j-used*block) (acc + (used <<< (3*pos)))

/-- Returns the j-th restricted-growth column using five or six colors. -/
def unrank (j : Nat) : Nat := decodeStep 9 0 0 j 0

end HammingRank

namespace HammingOrbit

abbrev source := HammingRank.unrank
abbrev rankCode := HammingRank.rank

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sourceList : HammingNormalization.colCodes = (List.range 9597).map source := by
  decide +kernel

end HammingOrbit

namespace HammingOrbit
def orbitField (code offset w : Nat) : Nat := (code >>> offset) % (2 ^ w)
private def firstLabelG0 (i : Nat) : Nat := match i with
 | 0 => 0x8d100011a24002c6880046892008d22401634480236912058d2240
 | _ => 0
def firstLabel (i : Nat) : Nat := orbitField (firstLabelG0 (i / 256)) (27 * (i % 256)) 27
private def repBG0 (i : Nat) : Nat := match i with
 | 0 => 0xb646d11248da22c8db44491b68891b6d111b6da22481b4448c36888d86d11210da22321b4448036888c06d116c8c222c918444923088b236111246c22246d84446db088b216111242c22246584446cb08891161111a2c222425844464b0888896111092c222c81844490308891861111b0c22242184446430888886111090c22240184446030888406111000c22246c84446d90888da21111b0422246c04446d80888d901111b00222d91a2059234409246881644d102489a2048d344091268811a4d102249a20590b4409216881222d102345a20448b4409096881112d102125a2059034409206881220d102341a2044834409086881110d102121a2048034408806881080d102001a2048da4408da4881236890236d12046d22408d944811b0890246d02046da0408da40811b2810236102048da2008d844006b8d020571a044b1940856328102c65022c4ca04389940831328102265022c68a0438d140811a28112c61020d8c2040b18408b0b0811216102142c204185840810b08116061020c0c204081840856344102c68822c4d104389a20851344102268822c6810438d020851a041063408204681044b1944056328806c6510058ca20089944010b2880234510058d1202b1a20036344002c68802c4d100389a2005134400626880044d10028d2200b1a2400e34480146890018d120011a24016340801c6810018d020011a04016344000c6880008d10008858d1088b1a21016344102c6880058d116d8d022d71a0458e3408adc68111b8d021b71a045a63408acc6811198d021b31a04546340868c6811498d021931a04226340824c6811688d022b11a0446234086c46811488d021911a0422234082446811408d021811a0410234080046811646502248ca0448994088d32811126502240ca0446194088832811086502200ca0446d1408b230811246102242c204445840884b0811206102210c2044018408b234411246882244d104469a2088934411206882220d104421a20880344111b40822db1a205a6344068c6880c98d101131a201263440b446881488d101911a2022234402446881408d100811a2000234409232881226510242ca2048194408832881086510200ca20481a2408434481646880248d100489a2008d34401126880242d100445a20084b4401206880220d100421a20080344011b4480236810046d1000
 | 1 => 0xa046880808d100811a200023440b234881246910242d220481a440b234481246890244d120485a2409034481646810248d020489a04090b4081206810240d100595c68892b8d111d71a21bae344415c68862b8d104571a200ae3445b1c688ae38d111c71a21b8e344511c6886238d104471a2008e344596368892c6d111d8da21bb1b44416368862c6d10458da200b1b444723688b636d11646da2248db44571b6888e36d10dc6da2288db44411b6886236d10446da2008db4448db688b2c6111258c2223b1844376308886c6110cd8c2211b1844136308882c6110c58c2208b18440163088b646111648c22249184447230888646111048c222d8d844591b08892361115c6c22238d844371b088a6361110c6c22198d844231b0882636111446c22208d844311b0882236110046c22246d8445b0b088ae161111c2c221b85844550b0886a16110942c222885844410b0886216110842c220885844010b08891961116c0c222b8184447030886e061114c0c22198184423030882606111440c22188184411030880206111230c222d8c84457190888e32110dc64222a8c84435190884a32111446422188c84421190882232110046422246884448c1088b6301115c6022238c0443718088a630110cc6022118c0441318088a230110c46022088c0440118088919011123002222b1a2035634404ac68808d8d1009b1a20216344022c6880058d102d89a2057134408e26880dc4d102a89a2035134404a268814c4d101989a2023134402626881444d101889a2021134402226880044d102469a205b1a440aa34880d46910128d220231a44042348812349102d8d120571a2408e34480dc68902a8d120351a2404a344814c6890198d120231a2402634481446890188d120211a2402234480046890246912048ca24091a24816c68102b8d020471a0406e340815468101a8d020251a040a634080cc6810118d020131a040a234080c46810108d020111a0400234081234810246502048c204091a20812340102d8d100511a200223440004688024688005b6c688b6b8d116c71a22d6e34458dc68891b8d115b71a2236e34436dc688b688d116b11a22c6234456c46888d88d10db11a22d2234456446888c88d10d911a22a223443444688b408d115811a223023443604688a408d10c811a211023441204688a008d10c011a208023440004688
 | 2 => 0x16db1a22da23445a44688a888d10d111a22d0234452046884408d104811a2280234410046880008d116c8d102c91a204923440b216881242d102445a20484b440b206881240d102421a20480344091b44812368802c96344492c688b058d1120b1a22116344222c6888058d1040b1a200163445b64688b648d116491a224923445a24688b048d112091a221123444024688b6c0d116c81a22c903444920688b4c0d116181a22430344546068888c0d10d181a22930344426068844c0d104981a22d1034458206889040d114881a2211034422206882440d114081a2201034410206880040d116421a2248434448886889010d116401a2248034448406889000d116d8d102d71a2058e3440adc68811b8d101b71a205a63440acc6881198d101b31a20546344068c6881498d101931a20226344024c6881688d102b11a2046234406c46881488d101911a2022234402446881408d101811a2010234400046881236d102c8ca20491944091b2881226510242ca204819440b230881246110246c22048584409030881646890248d120489a2409034481646880248d100489a20090b44012068802d9234459246889248d116c81a22c903444920688b210d112421a224443444688688b200d112401a2242034444406888480d112001a221003444000688b236881236d10236da2048d94408db28811b45102364a2048d84408db08811b2110236022046d22408da4400c8b1a21116344302c6882058d1000b1a22db18445a63088acc6111518c221a31844526308864c6110898c2209318445a23088a446110c88c2211118441223088a046110408c22001184459190889232111226422240c8445b63440b5468815a8d102351a2054a34406946880928d102d31a20546344068c6880918d102931a20226344024c6881688d102a11a2034234404846881488d101111a201223440
 | _ => 0
def repB (i : Nat) : Nat := orbitField (repBG0 (i / 256)) (27 * (i % 256)) 27
def repGroup (i : Nat) : Nat := if i < 100 then 0 else if i < 163 then 1 else if i < 289 then 2 else if i < 493 then 3 else if i < 559 then 4 else if i < 590 then 5 else if i < 690 then 6 else 7
def repA (i : Nat) : Nat := firstLabel (repGroup i)
private def rootRankG0 (i : Nat) : Nat := match i with
 | 0 => 0x81220417e39f8d7dbdf6a7aa5e8b7a19e7779c9e6d79a1166458115f42b10ab423508840510133fd4ff03facfe63f84fdc3f6cfda3f20fc73ea4fa43e54f903e3cf8e3e2cf863e10f833ba8ee53af4ea339dce7238f4e3013fc4f913e03f90fe03da0f403cb0f283ad0eb03840dfc37e0de83740dcc3610d803380ccc3320cb83280c9c3240c7831d0c702f60b2419d0660170058c1560430107037c0d2031407b00d095a256472a1ca07261bf46fb1be46f81b7c6dd1b686b71ad06b31a0067f19f467c19ec67619c86711908640185c6151850612170c5c117005bf16f82a70a942a40a8c27509ac25706f409d027009b01c807001bc06e01b405100b402b00a802900a001e007001a006400f002c00a92d64ad929e4a692949a62578958254895125409162428909242090424088fe23f08fb23e88f223988e523908da23608d723588d423488d0233c7251c906fc1bdc6f61ba06e31b886e11b806d91ac86b119fc67919e067519b866d18fc63e1858611184060217f05fb17e85bd148c49311fc47911e047711bc4571154454114c451113444c0a8427909bc265097c25e097417f05e009a026407101b006b019c061018005d015c05601540270060009
 | 1 => 0x114444e113444c0c543140b882d806f01bb064c18905fc12b04a810203e00ee01763c68f163bf8efa3ad8eb23aa8ea63a88e7239b8e6a38a8e223868e16066819605f817a04d813204a812603b7e51f8e7e35f887e1df867dd9f757dd1f727dc5f6f461118345f517c45c517045bd16e45ad16a45a11674599160457d159453514742c90ac42ad0a642950a4426909942610974259094424d092424108f423501a403900d403100840190053ff0ffb3fe8ff93fe0ff73fd4fce3f08fc13f00fb63ed0fb33ec8fb03eb8fac3eacfa93c3cf033c08f013bf4efb3be8ef13bbceee3bb4eec3b08ea83a70e903a3ce8e3a10e823a04e8039f8e7c39e8e793908e35144050f1438508141c50214045000ffc3f30fc83f10fb43eb0fa83e70f943e40f8c3e10f7c3de0f743dc0f6831b0c243070c183000be82ce07081b606d41b406c01ae06b41aa06a01a706981a406881a1068019f05d416805381310494124048c11f047411c04641170458115044c111044010f04380e4035c0ca02f40ae028008201f807d003a57c8f323a88e1237e8df63788dde37685120fc83da0f083be0ee82d20a8829e0a6828a0a08242084820e08281e207681d607481ca07081ba06d
 | 2 => 0x257c85120b4828a0a0824207881d607481ca06e81b44ff13e44f80eb43ac0e1037a0d843600cb8324067407b954a551930a4c192be4ad92a64a692964a4920247a91e63f08faa3e98f5e3d16951a3068a9a2967119be66f59b266c59b066b19ab66a59a8668199a6665988661d9856611982660597e65f58de63758b56285892624585f6154523136c4d5133c4ce1334493121c486121448111fc47b11e447811dc46f118c46211844571154454114c451113c44d11304260a882a10a0c27909bc26508bc22e08401fc07c81bc06ec19305fc09a0264071019c05d920247a91e5a3068a9a2963798dd62d58b06249891617d8596161855613984d1114426108428309f82560924210082c1d60724170013a4ae92b64a8929a4a546290fa43b90e843990e243810df43790d642f90bc42ed0ba42e10b442ccf093c20ee03b3052312dc4ab12a84a5128c4a2124c48111fc47e11ec47811dc46f117445b11684571150453
 | _ => 0
def rootRank (i : Nat) : Nat := orbitField (rootRankG0 (i / 256)) (14 * (i % 256)) 14
private def rootStartG0 (i : Nat) : Nat := match i with
 | 0 => 0x2cbaca4e8bded484a319000
 | _ => 0
def rootStart (i : Nat) : Nat := orbitField (rootStartG0 (i / 256)) (10 * (i % 256)) 10
private def firstInfoG0 (i : Nat) : Nat := match i with
 | 0 => 0x234451634421d952a08888b444a0d8d01c3b2a32111188874531a0837654624223190a8b0b410e6ca8c44846340d1632821d8d5188890c688a2c68843b29a311112688b08b1a308765446222288b1a22c68410ec088844591624688d0a01d8110908b42c28d81a14383022112168d811b18428760044222511159a234700eca884c446115a5488d2081d8109108c42b2a981a41383021212188d615318482760042422519151b03470e0ca8844c4631515610d21c818108910c66a0ac2c24393002112128d0a4d8c238760544222631aa42b19090ec40084448a346836340e1d941108889d68894468c03b2a5141111a8872831a8037654264223590a510b500e6ca84c4846b40ca232a01d8d5098890d68894468c03b29a131112a888e911a8307654246223488d544470840ec0488846a119a8c0e109c18091090d4631518c4213b00122112ac88a981a83706542426235888d508708e40c0484886b310aa16211c980090909568434c6141bb02a121131ad422a8c884762002422455a30531a106eca0848444ec443b03461c195288a088d8427602d4381b2a113211b102ec0ca87063542262436221d81a30e0ca6844c44ac21ab086a1cc195089188d81a36221c3a1030112221b0b42c4588742600224425620cd85850e6c0a84484c6c4c8b13221d1880089091588b16168439b282112113b190ac611876054a222823630558c150ec06a8444c86c642b18461d814d08898958c23632143b182a111231b1a22c6888764200222445632858ca10ec6a0844484ec681b1a061d94128888a0d8d036340c3b281a111132b1a22c6888765304222247634458d110eca814444452b444a2346421d97828888d4439418d48243b6042111ac852885a908476c0824235a0651195210e8d8104486b444a2346421d9302088954447488d49843b4033111a435284639053876064423506650a1720b06ec0c8486a2c4a14664161cd819089564454c0d49c03b4031311ac232888b9085376062443594251133210ae6c0c484ab421a630a4e1c1a018898d68894468c843a9b031122ad18298d093876080622275111d22352810ed80904469113a818e540e1d811908d42175085ca841bb023121a8c0ea1199508736046225488d544472a610ec088c4688d1ad112590820811110d31a15a304b21401022212a8466a3039538076044263546456a112c9040408848aa318a8c6254e1c1811089d64454c0d4a403b6021411ac42aa80b95803760426435981550332b00e6c084c4ab111aa10e560c1d810918d71115c444b42101021222acc42a85895837060424275a10d3185290e0d8084506b501aa306561c0d81089956a1154644ac3983021123ad18298d0948760c0422296221d81a3300ecbc054446c213b016a6011db00a108d881760654c03a36014121b110ec0d1980764c028225610d584353060ed004cc46c08bb022e6014dd809910d8507604ccc02b9b013212b1066c2c298370680262636221d81a3300ea6c04c48ac458b0b4260dd82009889d8435610d4c203b6012411b032ac40b985037602464361615883330a0e6c048c4ac0d1b110e614c1d809118d8d1163444c32101012222b0b42c4589853706024427620cd8585308e0d8048506c4c1b1306615c0d8090995899162644c2b983012123b1162c2d0984760c024229632158c2330e0cbc045446c60ab182a61c11b008a10d8c856308cc38326011412b1846c6429873068022663632158c2330e0a6c044c8ac650b194261cd82008989d8c2363214c3a036011241b1a06c6819875036022465634458d1130ea60c04488ec650b194261d18300890a58d036340cc3b02f011151b1a06c681987604c022285634458d1130ec6100444cec688b1a2261d90300889258d1163444c3b287011115
 | _ => 0
def firstInfo (i : Nat) : Nat := orbitField (firstInfoG0 (i / 256)) (87 * (i % 256)) 87
private def genTableG0 (i : Nat) : Nat := match i with
 | 0 => 0x786543210867543210875643210876534210876542310876543120876543201876543210786543210867543210876453210876542310876543120876543201786543210867543210875643210876453210876542310876543120876543201786543210867543210876210543876453210876534210876543120876543201876543210786543210874365210875643210876534210876543120876543201876543210786543210867543210875643210876534210876543120876543201854763210867543210876325410876453210876541032876542310876543201786543210867543210876325410876453210876541032876542310876543201
 | _ => 0
def genTable (i : Nat) : Nat := orbitField (genTableG0 (i / 256)) (36 * (i % 256)) 36
private def pairLG0 (i : Nat) : Nat := match i with
 | 0 => 0x11b491248000
 | _ => 0
def pairL (i : Nat) : Nat := orbitField (pairLG0 (i / 256)) (3 * (i % 256)) 3
private def pairRG0 (i : Nat) : Nat := match i with
 | 0 => 0x16cb1d8d58d1
 | _ => 0
def pairR (i : Nat) : Nat := orbitField (pairRG0 (i / 256)) (3 * (i % 256)) 3
private def firstRowTableG0 (i : Nat) : Nat := match i with
 | 0 => 0x987650987640876540987630987530876530986420876420
 | _ => 0
def firstRowTable (i : Nat) : Nat := orbitField (firstRowTableG0 (i / 256)) (4 * (i % 256)) 4
private def planRawTopG0 (i : Nat) : Nat := match i with
 | 0 => 0xa484042901470a305142881430a1001c00c0470a0800800202c002850001613e014001427e00b09f011c00a13d0228110086042020810004804001f80f807a03c09e007827601c09d00e027213801a84dc26c03201880c005e02e016800800202c00280ac01600a00484d400e006015002426a00700304d026613207d84c41f613007d84bc1f612e09684b00c812b08304a8252128093849823c12504084900c8123091048424011f08f047423811b08d04640c811808b8458220115053845422811304e04480c8111088043c21c10c086843020210b08504242101070830414208103053840820210007f83f81f00f907e83f01f60fa07c03e41f00f707b03d40c80aa07a03cc1e40f107803bc1dc0ed07603ac1d405904703a41d00e707302d41680b507283901c60e207083801be0d404c83780c80dd06e036c1b40d904781401b004506b83581420a0050828008003f06a83501320d303202a81a40d1068033c19c035066833000a0cb06503241880c8063831810a0c5062030c1100c2060830017e0be05e82f01760ba04402e417005904702dc16c0b505a01b416606d05902c41600af05702b415809a04c82ac0c80aa05480e41500a7028814009e04e05301640b00570528290146002000823c0a00a201a828414009f04f027c13c09d04e026c13409904c01900c609704b0254128018049824812205902c015c12008f047023411802c002822c01608a0028224110087040821810a084041820810208003b81fc0fc07d03e01ec0f401e03c81e00ee07603a80b80e8002000803400a073005802801207200381c40bc06f02f01c00bc06f02f01b80da06c03581a80bc06903401780ce06603281900c606203081800be05e02e81700b605a02c81600ae05602a81500a6052028814009e04e026813009604a024812008e0050230114088043021010408002402000fc07c03d01e00ec03c03a00e00e407003701b00d406803301900c406002f01700b4004001016001405600b005002405200700300a80120290038018050005013809804a0240118088042020010808003e01e00e807003601a00c806002e01600a8050026012008804001e00e006801401800b005002401000700300100060020008014008003001000400a0040018008002000
 | 1 => 0x10686f03761ba0dc88d846a23402288cc40a23211888c045e005117002c45a22c115801c00c02e016800800204700288a829a1ad11488a018822704181001021ab0dc089840e225112088c444221110087c0ee21e10e850c438007003029014600200080b000a08b005822800a21b022821c048082012020807e21a01f820003c10500e086443021710b00d43f421501a88500ea047109800800221200288440161610b0057c00e2100b0058841e1c402188380821c207206441c820d106082c41420901e882040e14d1030814408203101052028e1460a2851028614200380181482010010004058005100002c27c02c002880001613e02380143fe045022010c08404102000fc08003f01f00f40781fe00f07f40381fc0fd87e806c03501a00cc06403101800bc05c02d0010004058005015802c0140090fc801c00c02a00480a400e0060fc01dc3ee0e40fb02c43ea03f0fa02703e611a0f907c403a1f00f787b823c0410f685683140b10f607a83d61ea0b9857023815a0f485603d01550f380d43cc1b20f286083c81800f2078c22609c0f1024c3c21540f0006c20410d081040421610a0ef87783ba1dc0b985283b618008104043b41d90ec051c3ae0ca06483103ac1d50ea074c3a81d30e902203a21d00e7873839a1cc0e587283921c80e387182c002d0e287103861c20e0870037e1be02086f43781bb0dd06e43701b70db06d43681b30d906c41b204700286c03541ad0d7810835c1ad0d6010807e1ab0d506a403e1a800e869c34c1a50d2068c06a1a20d0801434019f0cf067418c085042020c10419c0cd832833419906d86600780ce00f033403e16b0cb86580121950ca064c324191021864031e18e0ad063431818b0c506243101870c306143081830c1060430017f00285f801600a00484d400e00605205f400400100200142f817602205ec2f017a02205e42f009c0bb85d82ea0150ba05cc2e41710b805bc2a209308085b82ba16d00380181480a30010004058005045802c2d800501385ac2d40c4042020c04602001085a42d00880b3830427416609c806002e09200a85942c8163017058800400100680140e600b0b085802be0070af057400615c0ad85682b21580ab83902ac15500e05502a61520a8854029e14e0a6853029614a
 | 2 => 0x10805806023000e201043840410e101043220410de85c45fe2fe17e80f45f82fb0228be85f217117c0bdc0580050a0002c45a22c154801c00c0a405180080020b70a6810418e15a04283904800b101202c41061b212903644a42f612908fc58e03f12000fc10a2ac0a68bd429a0a70a680fc48009c012027010620405e0bd05e62bb05e0bbc5122ef179020404803900f03641780a700f0bb45e22ed1780468044039013036429a0a70130bbc5062ed1770bb45d80111738bac5d41ad0638ba45ce2e81738ba05ce1ab1290b985ca2e41718b885c21ce0e689b039626b17000145be2cb13a86745bc2dd06406745bc2dd16e03285b62da16c8b6030e2d711b0b585aa24112c0b502c002d1698b4833a2d10208b443821c002086f45a02cf0bd80f859c2cd1660b2c5942c90d906c41b202e002894c4a4251164093c58e228120093810a24d12d8b1858a2521620b0c1b62c201e0b0429a2c0121801457e241064831018a23f043031018a23f152822057c2a315e8af0576209112880840e0451198ae814817d0010004058005100002c45a22c115801c57200915c0adc56c0c40ac85682b20430c8056831a2b515a0acc5642b11580abc4822ae1568ab05560a7006801455400b11688b05520070030290146002000811c00a2a80a686b454e228120010004822704186ac46c2a615285345482a301c8a8806e2a10130a8053e14310e001c00c02e03a0008002212002884401629e0440a7453829b0720a6848029904087d404829814b8a581d229514a049c3241ba072020c5222930f88a483e21fd111047852218a058808052028f05e0a3851a28c1458a285122880120a1c50c28503b89fc1b61fd0fe0a1050627c1410a0450027900f09fc4fc1fd13e89f04f61f701109e84f22780a389dc4ec2750ce89d04e62720ea89c83aa27106509c04de26e13687344d81cb13589a84d2268133850c402266132899041c263131010c384261130097c4bc25d12e096c4b425912089604ae25612a895005c00512989484a2250127867449c085114031049a24c125892846c24912403a448e246122822048824300289084820c912003144800c511f821847e0c305e08f831a1b211e88f007c04506c88ec08a23a11c85802c42380e2070c3841c111b81043221bf
 | 3 => 0x1f6866080c405202010480640220090007fe3fe1fe8b647f82bd1fd8fe87f23f81fb8fd87ea38c1fa0fcc7e43ec14e82047e23f01f788107dc3841f68fb07d63ea0fb84687d23e81f38f987ca3df1eb0f907c63921f10f847c03df1eb0f7c7bc38c1ee8f707b63da0e68f647b03d71eb0f547a83d30a185f47983d20c907000861c01e888387643260c60d987a01890650f3c79c24c1e68cfc79836d1e581547023ca1658e4879224f16e8e3875238e1d48f2078e3c61e289484923c41e18e807843c11d28e9078004b1df894877c3bd1de02147763921dd0e487723b81db8e281b618b06c8ed873a39c1da8e307163b40b0058875a3b314886400821901d907087621bd14588c47602090440ebc75c1b80938c7475a3ac1d580b000a2000058c0c28621c003801805c16200100040aa3811d5090471c3a911408fc7503a71d40e9c74c3a51d20e8c29a2241d10e8474039f1cf0e7473839b11608ac00e39a1cc8e6072e3960260e0470037f1ca812c72814d1c98e487220831c80e3871e38e1c68e3071638a09d0e243003881c38e1870a3841c18e0814817d00100040983811c00dfc6fc0481be8df06f62361b68de86f23720d6031c6d83120bc82146f03771058dd84163751ba0b1c6e63720d609006e23701b00dbc6c036e1b689006d836b0bc80906ca2521b50da46d03671b30d785b60851b28d906c62251b10d846c035f0c58d786ba35c1ad8d4c5f414d1018d686b23581ab8d586aa0831aa0d4c6a40320080d446a01c31a78d385ce34d1738d3406034c1a58d286921cb1a40d1c5c82e31710d184da1cd183001468a34412889404a23431288d0c4a22500dc89306843411658d0067e33e19e8cf067624c19d0ce400a2df19c0cdc66c3351640b786680c81538ccc6643311980cbc65c32d196094865632a11b0ca46501431008c9c4ca043107010c41c0430e1010c64c1a61928c905ae32316a0b5448225812b869864432105200146402cb0d688a435a2dd0d68b7435a2290c486e063831f1208c7863a2d916c061c3121b818e0c6c45822b0038018634319001000442400518c002c62e00518b0c5462826316f0a9c18a3130430c48622310187883461c30d1860c2c29a30a18488946103071830c140040010bf801460800b181850c604007
 | 4 => 0x26012fc5120bc25f12f47f84bc1d78ebc9762d825d0af09721b825c10a06244b21b906b096e4b625a86e096818825992c88224b11b585e49604af25712b495800515f92ac6284aa063090095246806292a084a4a7253129457a231252128c4a44a2250928093e49e0a185f47983d20c907000861c01e888387643260c60d987a01890650f3c79c24c1e68cfc79836d1e58c1800a49d1a209444a02511a1894468625112806e44983421a08b2c68033f24e0d2c93624d12612689320052308b2c4ea19d16f0b7419019d16f0b745b80ca16d8b685b22d80c386ac46c2a624c09048fe4820dc0db433a31324b8de44ba4960d605e41884900651254908494237124c8fe49206206709224902478dd018e48e2468c9491848b12e86b010a4892450db410a4892440bfc90e4860dd05e41064850c403689081a52418bfc47c2f82410bdc20c23a04412049001a523f91f847435504091f420c47c11611ec8f435019b11e48f04770e088388ec47523a11cc8e447123811bc8ba2cb23711b48d846b235029000a43521a10cc8d243316406b45ba1ad234097086846721709308cc4650d30c886421ab232118c8c40052308ba88c045f22f0b1c5bc0c70640a9c8ba45c22d8c9834c325192116848245922c08d88ae4560b001d08aa1c402188380821c207206441c81bd0d30c9464817701e81ec17414d22a114c0fa0da17b914808a29112006b808617a0208a4004845101f910417843d228113c89c4422209134898024012112407a0c40c9112c894449224020452217b020911c88a081148911888a44421f04685202b30ad110003c443220110888210422010e087e02201110f806a43d21e10ec2e243a21c90e086e43620b829000a43521a10cc4a043221890c058e1ad16e897049842f2170ce085a1bd21610ac17c1ab1208c8485400506590a46284282138d0c18a42606288fc84a424211863484430d11a85dc84242005d011447407b004907c83c2b60208b442b415914e064016218d0b8907483841b158906855e25220c8ab48300a820b80b800a41612086b438204402188a048022811f86ac6460be06182f047c18d03e8b080f60bd02290548282252098ef475039220910448203922078e3881c3b81ee903481840b18e010c81440920402fc80e38c
 | 5 => 0x29d14f864253e29e94f039604101f94eca7453908b94dca7053717b93e49b426429b13ec9e61c327994d49e4504218897c9b4534297917c9e625f29994c8a6225f23313f84ec5302979408a0450028114b88cc4fe1a006f04ec52d2920b1c33a4f4281097c8cc1bc1a014ac8e052c279137c86226421894aca4e52b26a13e45d426421893ec18e1c306393e4a544f927d13d84ec1c1128010c45229c0ce941086250306390884981b729414a4a502dd1149374a4e42227d0b64370526292861ca4a23f0d610889f42d927a8c381941b7292061c9f84e927493f868030e18f13e45d4263234870492e4fb06393e49f44f927c13d84a41c124b810c4ba29c04293d89ee4f627a948c5961c327994884c65130e08ec85ba1920ce8d304ec51828b94849aa5112678b1c33a52028f94706204f326f9478a3a51c28d946838219d27d943064619d27d946464650e28686bc0860c414e1434482518288945c9385060d314586425082279138194515060144499e44f06009001885082831450482192163944c3821ae0218a444803b111f91385e6508289144469844f2271440a1e240120143064619d0e19438a1a50c28583103241af021912407a0c40c9142807a44b225020452217b0209104178509220913c89c44222090f48a0024012112808a508283941834c43b0b890f487850517b93d84ec1c32798a7033a1920ce941086250306386f04ec4f42810b1c33a5010d6097c8cc1bc1a00c3819450027f93a49d236727493f868030e18f06301944fd27e090018832027486f068018c18f13e45d426421893ec18e1c306393e49f44f927c13d84a41c30638a7010a19204293d89ee4f627a8c1800a4f426d09449e64d227990c89e44d221886e44ec4f11a0896c9e04a527793b89da4e8175139c9d800527591704ea2c70640b1c84e25016f08a45b82f318f13a85b236627493a05d44e727306e024e4e5272138c9c44e113191dc9be4e013191dc9be4de26e937085e4db26d13649b034426b93589aa4d42698c1800a49d1a209446864d222f93488be2511a186e45961b71a08ba89a24d0267933899a24d165926c9982f3265870499404314d090099222926406b098e32318f10346ce40b18e010c98c4c5262130498003d261866057640520201049844c1
 | _ => 0
private def planRawTopG6 (i : Nat) : Nat := match i with
 | 0 => 0x3058264c140991128114c1260530417708b248430381147fc0353031814c0860330103e0c0209930003b8bfe0ee2ff17f4bf80992fd97e8bf25f807797dc1e25f62fa97d0be65f22f897c009e05704c97bc1325d604c97b8bda5ec04c97ac1185a32f50190b880992f497a0ba85e700097983445c7046968c15a5a3067968c19e5e5120968cbc80642e202641a25a704c978c1182470228004bc41062f08008bc05dc2ef88fcbbc03f2ee97708b24842ec176c8b25da00084185ee0012ec9210bb015e2c4975c09e05704c97581320d204c9754ba85d304c97481185a32e88190b880992e8173cb9c5cd000968cb985a12d017101325cb2d39728b925c80008004ae61012e38234b460cf2d18250b460941238114b465c603217101320962d38264b8a08c11080d40025c404c970cb4e5a704c970811808c2e08bdcaf00012e00480b7e0022df1210b7a03f2de0270b7648420a8418b725b820a914c00212020b8004b741062dc96e01765b70008004b6c4172bc0004b6a5b42d980040e205e2d901780de05e2d70178b620992d81694b5e05e2d7019c0bc0682d696b01325ab2d31694b5405202f01740b805b2d48264b505a72d31694b48052029168cb445a12d0167cb3c59d02496700a459b053966800459901f96601380bc02280f408a59706c80045640a72cb16540ee594000911406a0012c99648b225902c79638b1a0010009630b16578000962814e5880008004b145892c4000400258700b161800458504e1610214583013007804c5820d11604ae45802bf800402e09300095f802857d2be15ecaf400e00715e434457800095dcaec57500095c8ae81630008004ae45730b180040025722b8858c0020012b815bcada56e2b693b8a663742b615ac93456a19215a4a9654c2a58dd035836d2b40db40823ac17f159cacc5620c415949485641d80d9024e56308f15885b055a0999584ac055f2af157423c55c08e156c34c55a0b88d5822e55908815603f45582ab95582e255521c9550220553087154821a55208095443705500d60d345ce54f173953c5ce54e173953431054c2a59528a045492a4944064244d17b89b839619d0ce9520a045442a39518a8a5441e6873c3960c406214ec9f8543274950879a5410938b8439604311f9500a7e53b
 | 1 => 0x2e68004c5c6c50a298b0c566c43150004d866c236080040022021fe15e00020011010aecaf0001000966cd8067d001166407e59804e02f008a0bc022965c1b200110b07e8b2c59503b965000201e01a8004b266bf2c89640b1e58e2c6800400258c06c95e00026be0fd1af40020012c5029cb100010009af01106bb35d1ae4d706b70d50220d6c1f103b9ad4d686b33591ac4d246b03579ab8d5a2cb13b1ab0d566aa1631aa4d246a83529a9cd3a24106506202ec6a63529a90d466a21659a84d4060e12085acd3e69e34e9a70d3669a34c9a6048222502284cc3bc69706505341100bc0228ff806a6960441a54c7e6940079a4cd2469113597f83945fe0e51a4058c68f2be1a38d1a1cb346073401c5f531697ccbe468b2c69a28d126883439a18d0a11e179094837668419f8004a5e42f0009a0cd046813400534b9a00133f99f8cfa00233e08fccf667a30b19e411004533c0c840020ce33b9604cec67523680040ee03500099d0cd467300119c818808304180800406710b499c05cc5d833799b8cda001336068800266b33516042bc669334199cccc665332198ccc411c330853431666018e8004a041b7000997ccbc6232ca8098b2800132e86dcaf00013101970c3e00132d8f2ccb40010009964cb0657001195807e65532a177093607701a994c5ee00100c1948c845db22c97680021de0498004ca26503278004bb65c92e400040025c117b95e000264e321993400464c040808004064b3259928c9264831f96e4c8e55e3230004c8a1010009910c866423208eac57400100096d882e5780009900c7e63e000965402663d31e18ec23663a31c98e019463703b98d83c263500098d0c660013190534c626300ef18bc00262e3168514c5862b17a18a8002629314189c0020013130d6caf000100098942025780008004b361802cd0008b3203f2cc027017804501e8114b2e0d900098903006232ca81dcb2800122280d40025933111644b2058f2c716340020012c61884af00013100600c3e0010009880abc61f0008004c3c0fb30e9770c384840d3011408a03530d986883248430c0264c3209930c0264c1e09930b9858c2a10630a0264c280993098264c200993091770c220353058264c200993060264c1e0993070904c1a0933050264c18099
 | 2 => 0x3b417cc3966bf346872ce1e1cd0071d9cecc7650011d90ec67622179d84ec075f1659d78eba75c3ad9d6867e0013ac9d640027021209c045727583ab9a28d1275624b1d54ea87283a98948ad47522368004ea22960009d40cf27113400534b9a0013800918dfe00216e831c48023f01200fcdfc08324d8d280026fd37e1beccde5f13368004e9e2460009d3857674d0011d30e9674a0db9d24e906f11209d1ce8c6df32d9d1463a0013a21d100026bc02298c4cb63cb32d00040022023a195e00026e70db9b9800215e3a11d04cce6663a01cfce7c73d3589cf029a0da39d976800273a01d0004e7249b347965404c5940009ce0e6e5780009cd8936735000976cb925c80008004e682ec33e800847e08501200fc04409c37100806426e10009b807f86df3999624e640013988bb00026dc0c39b6c0025b805d96dc0020011531b84af00013810328e6072f3971ae8e5a72c065022017804535d9cace547293941ac8e4e7262381368e4a69d3921c8ce446923909ac8e406af17509d8e3e69b14b86a8e3c6af38e9a94e3834412d8b2ce361aa04401dce3427612903285e6241179832844a0451ff00d4c3669b3049c6403c718307090444a04538b8b98e2c00f38a9ac8e287132ff09acbfc26b3891a48e2257c3881a3439670f0e68038bea5f42f98738e1c6c13869c30e1670a3849c205d41b80939c1ce0c7050009c10e060013810904e0268014717340027001231bfc0042dd063890047e6fe041809007e49b1a50004dfa6fc37d99bcdf466d0009be41b200137c1bdcdec00237a9bd0de66f23788904de049b3779bb8b7266f37699b40020880228004bb23212ec0ae4dd82ba3451a24d106873431bac4a418808f1ba8d0833f00094bc85e00135e0114c6259537496500026e821795e00026e70db9b9800266f3729b900020013718880cfa00211f821404803f371008004409c1909b840026e01fe1b7cd986de3668004dba1fa0009b7030e6db000976cdb45c80008004b822f72bc0004db26d836b8008dac6d536a19ecda60453690c84da26d03679b30d9c6cd00081dc06a0012dd0bdcb726cc3659b280020011530c84af00013200bdcc7c001364881857463c3331b202f212536386e04820ca36309604ae0011fc0aec0026bc0a698c4d00088
 | 3 => 0x1d2201900a8041ce1f887387e24019f750048012f38004b3c8000290e80ffe7dd3ff0ff0ffa3183fe06dceb475a3fd9fe82f27f93fc061c9d400127493a40027f70c39d70c823fc1028004fec4a42bc0004db818736d8004c823ab15d00040027f515d9fd072e59e1e11fcc59659e1cf967873e59e3f90148fe27e43809fb4fe07ef1cb1678fd40523f706dcdcc0013f69fb0fd63961cb1678fd437f0291fa4fd07e70299f987387e53f21f8c70c7e21c31f88fc27dd3f01f7cb9a0012cf1f6c0a43a03ef1f74fb83cb32d000400259e3ed8dfc0a43a03ed1f64b387d812d9f5cfac7d53ea1bcc5d445c11b09044a47d33e91f44fa07cf3df1f38f9a7c33e61f2cf8a7ca3e49f20f8e7c63df1f14e1045c3e190a4ea62411290bcce101b83758bcc5d445c23810a44a42f31129f10f8624c22e0b2c5d42cb12d86e04a41880a682f0ea618839e0114f8437017506e04a44af3e09f0028c7bf3df1ef4f782e23dd8b88f767ba3dc9ee00027b70e68038bea5fd2f9872cf6c68d0e59ed4f687b30011ec85ba70438193686887b13d81ebc36e0013d710bcf5a7ac1751eac0027aa3d48004f5032b3b28008f4e4f3063831cf4c31311f8214f4a6923889e90f467a20009e84f4000137e9e7cdf62103cf1e74e1a6663a008fcf3879b17515acd6273b39d976800279a3cc8004e0424138099d8cea46d0008f2c30e7980011e5c47e52f21789d85967963b01e5430e0013ca06dcf266c9129179c0027923c88004dce1b73730004f204ed3c7800400230c3c715e000278d1851e3000478b0ce821410a78a0ce00fc1067891631a3ccb64e918e8004f107870009e18f0a7843ad9e0cf0400100091a86945780009e046427800008ae4efe77e3451df4ef803f3aa9b1c4a456a33a9decef64530009de8ef200135e0114c625db22c97680026263bc15e000273624d9cd40025db2e497200020010650948eee08339400801942410cf86a833e14d3940918eec7753b69db0ee82cb3b98d106884703588bb0ee47693b69db0ee22413b78b2c5962ea0440114ee22413b8011419424104406a84ec2cb0b585d8ede2cb3b709040ee63713b0b2c1942410b580985962ea120894819424104401141942522e49b840622e73b69db0ed61cd3b50734ed41cd33c9da4002593
 | 4 => 0xc39d70eb675a19f80046423210009ce493668f45721e915a8ac455946d15450b3aa21d49365dc454a2911508a73bb227514c8a53b6a1a8ea48a424e92711468a2450a2804988053e51ddcf8a89f44f869913c89d44e226c5e680544d1ca0ea689644c987113061642f1ca10f46b133ca1e90ea5dc30e1210642897283a258c3489544a18590ea5dc266a24d124891448223d11c88d4461ca10f488b43a1c251140013819c0c00275033c9c44cec49b23680050ba85c42d800911234342d2164c2c679444221c85e42f000a218e0688533b19d48da0011908c8400288422ca20c00488216ea20447e88035899e4d6287f24d9a3cbb64592ed0004d5249b000a110cea68f33b1208b6e87e33321f42f284a43e17709365dc30e1164bb40010830bdc00287b22c9760bb64842ed0004d5249b43d126d0f287843b99e90ec87133a8c850ea3213e31db50d086743a21cd0e487142f19e50e023e437a1b90da2cb40089050d886b4351db50d2105434219d0cc04540089050ca56b30b19e50c8862431a1890c286042f8b290bc67928c126c8b22f728c126cc2c6792ee126ca10321354926d0ba85c42d80090b485942c215d0ac85630b19e4e08703000a15485e7ad2ed8c84bb40012ee126c002854429a148004851428213ce0684e426977493684c0db9e4cf2066338280045ee2f700097646425d82ed96d10963043bea1290928484239858e76484241105508c001090211400284433a9a3cb7010622980048b22f7181000908623f42100fca3049b354926c90832100096e85ee5b92ed9210bb400128b0c8400284142020fd05c83e278a0f5078323120890408a83b278a0e90727e241c20dd06c83541a1f890528331e7a0c90067e240fa0c505c8304149f8904a82f4161dc105c75a278a0b505882b120889408a03d022a0a90527e2412a0a05968044129f8904482701aa09904a7e241120904827e34119f890448214100f587be81c40fa07903a8181eb8f587ae81c40d9f75034710346872d0328181ea8f587ae81740b1d1502a17e40a10bccc6663409a0483587fa40886dc94a00128114080027940db9e4ccb674518e80050202f43fa0e5cb3c80f4070d10b3c3c22cf0f08b3c80d029203100a80b3f6a028fde3962cf20240a4808310a01c0a67e6
 | 5 => 0x3819c1085e52f3821c110b48593821c0ca4890c49aa43d268933484a420bda2cb2ea09049f890649924c51a293042d2164b9c1aa2ea090524c76d3e31db525e92e491a488e5067942f19e50bc6793e31db50d086743a21cd25a77642f19e525845b437a1b925692a48e0d1125292843621b123a483434219d24e2cb48e0d1114e776432a194d6249b3e31db514e7764351db524c76d42f19e4a3049b492926d0ca8654922490f8c76d42f19e4e4267942f19e524692243ca1e124291e358926ca3049b42f19e50e8873490247ca3091e3e31db523a483434219d2383444368b2d23691a4539dd90e023e43a21cd2322414368b2d0d886b4351db50ec87143921c5230917430a180f8c76d42f19e4cea32142f19e50d476d30b19e4a3049b39099e4e0870448b1c1122a52f21794bd2289134892444e0c52f48424250b285a48814bd21090442ca43d2045023819c10e0870421794bd0b48593821c0c36e5024871408e0670421794bd2062cb4868904a4890c485a4292129084838d10bda2cb2ea09049f8906482a4110b48594818b2cb9c1aa2ea09052045024808008e087043819c1120034347f8b74a5e52f000a15505c7ad3c8198ce0a00128106dc0028fe1e7a3f40048fc41710bd05c8fb16ea3e847e8f92789e4ceb61b72528004a041b70009fdc30e75c47c23dd1ec8f547a1c251e67034791ddd1e28f04779a191dc00121790bc0028ed3b6a3b115c67926b00051768ba45c8008e08703217a14116e8b74351db4a5e42f000a3ac36e79333b126c8da00130b19e40027ae41723a905c8e9471a3a09e25293b00db4e908e7278a3991ca8e44719ebd06c8e2465a3851c08df46ea3791ba8dc41b198d05c8db46d11991b25241e79e5505c75a278a36105c8d7381a35885e8d53c8a3511a68d2468a3410b28cf120a33808a18b466a3311968ca464a320e068c735b231808a8c5462230c0048c241b23049e28c012ea2fc3748be4171eb4cb6187275000517a187000a2f0e8c6df3c81d1502a17e40a10bccc6663409a0483587fa40886dc94a00128114080027940db9e4ccb674518e80051768ba45c80091702dd3821c0d0d476d45ba2d836e1b70009eb885e7ad4571ac49ac00124d926c0028b53c722d00048b34591d8885e8b14582200cf28af
 | _ => 0
private def planRawTopG0X12 (i : Nat) : Nat := if i < 6 then planRawTopG0 i else planRawTopG6 (i-6)
private def planRawTopG12 (i : Nat) : Nat := match i with
 | 0 => 0x4d1a6887ac9a21eca6847409a04b8872d2e08181ea8f507ac81740ca0612da00509f802d33e0481be8df133c3991cc0e5c72c011173a67533899b33ca6685ce99a173a6685ce62011fa6653309894c40b8931a58f0e6a63039698b4cba60826a007003261832a002000a61400a984005a65828e9954ca264ccf09924c826453209914c8263c8a298e137a634b1e1cd4c6072d31698a4c4a62130e9860ca8008002985002a6100169834c104d400e981019004130097f4bf1f012fa2e74be8b9d2fa0304be25ec5ee9710e5a5c12c69624b08b892e69720e6a5b400a13f005a5812be16d00380192dc00300100042901470a305152f41480a3851828a97a0088b9d2f29784bb926d2ec2e74bb0b9d2ec2e732880fd2ea9744b125845c49734b907352e21cb4b825bd2be16d00380192dc00300100052da00509f802d2d803201880c005e14701900c406002f4b583e01f296a4b483ed2d00f807c83e12ce9664b281912c80f407983c81e20f007783b92c69624b083a811e08e04682300a205002781392c095f0b6801c0e205e4af01740ba95d008804001e00e4ae004402000f00725710d095b43a254121090942ca16925a7763e31db52b494e43a25410b285a3819c10f8c76d42f19e52b285a48b1c112b02764ab03288e03441750b2d22c70438314bd2ae0884ab03285d42cb1290904f9e76d45319e52aa434253923d2a82414a9011514c67943d126c94e48f3e112292a61764a901152a22e743a2540d0c70433194bd29e67943f926d24094e4902538e0670421794bd0bc67928c126ccc652f42ca16929a1cd4a507352981cd4a48734eb45023819c112961cd4a507352921cd4a387350fe49b3e31db52921cd4a3873528e1cd4a2873529032142f19e528e1cd4a2873528c1cd4a287350b485a42ca1692887043819c1128694248a244ce0670442ca1692109093819c1126a90f49924c522a52f42ca1690b485a3819c1121290842d216485e52f48814bd0b285a3819c1120e3444818b2d282940482a41127e93e49ea4a92783442f68b2ca4890c49aa43d2129084838d10ba872c2f68b2ce087043819c1127652f48a94bd228913489244485e52f3819c1127452f42ca16926493149ca4e126e5023d794090b285a3819c110b2930381a4d9204502
 | 1 => 0x52da7993dc9ea4faa8014b41cb4fc02154b29f34f727993d69ea4f5a7a94b000515f89014ae8a94eea1794ac85e52aa1794a836b52991b54a4556528a9403249e4527890149ca4d4c10ae1498191525a928a0aa4a28b2924a2c4d6524291ca0a58a228a8e548c024522a910478a43521261800a2b0012289548299b4e1a6fd130a4028c288c522a3f51f008947aa3c51da8e9472a3801209193c400551b820d46c5184ef942146a45951a91654680245199769464a3151828bc0442ec517008145aa2c4d10f594569a6515269140a9a34d10f593443d95148e8145098c0e5a62d0303d51ea0f5902e81940c261400a2aa005a67c09037d1be26787323981cb8e580222e7513a89944a76d5120b9d4482e75120b9d4462dd5112885420a0f17128554281cd509872d424a20505a82800e0065070588004001506801440000b4cb051d43ea1e50ea871436a1950d2865434a1950c0ec542ea1650aa85039aa130e5a849422a10507a61d41c162001000541a005100002d418a0b505001d3020320082825410a0750328145cea05173a814060a045018c853181cb4c5a6293129881712634b1e1cd4c2801455400b4c1a6080520070032618570002000852028e1460a2a5e82901470a305152f4011173a67533899b33ca6685ce99a173a6685ce58a11fa8093309894c40b8931a58f0e6a63039698b4cba6080520070032618570002000a61400a2aa005a5b006403101800bc28e03201880c005ea0150027fccea9fe173a5d85ce976173a5d85ce9fd041a6f01069fc42f27eca309fa33aa7e8cea9f90e5a7e04809f74fb27b93e69f54f9a7d13e69f20e5a7a00489f14f827953de9eb4f327b93cc9e90e5a7a01069ed4f327b13c89e53d027ad3d49e90e5a7a01069e74f327953c89e33d0278cf409e2002a7840489e044c277ca309de28c2774a309dc4eda768bb49d94ec275d3ac2914eaa7500489d34e9257c0069d14e8273d39c4364e7141539a505236a731396436328a7293709c9011272138e9c64e2a7112dc0050a780893369c34bba7093829c04df9420c402904df26f53589bc4dda6e93729b84db808936c9b5002809c0409b428426cc87a9b220aa6c882a9b101126c08a60194d7a6b935a9ac4d5a6a8c969a94d426887ac9a74d3269534897d
 | 2 => 0x57325f95ca97d173a9d05ce97d01825f15c88624b8872d2e0a11508283c5c49734b907352da00509f802d418a0b505001c00c96e0018008002011173a5e540097733aa6685ce976173a5d85ce651041ab8d5c49894c40b892e69720e6a5c43969704cba60805200700325b8006002000a5b400a13f005ab855c0adf3942b785cea24173a8905cea24173ab7418eadc063ab6d25aada3e32b64e50ad856bab58396ad522fab51592a60569ab495a6ad2568ab40396a64163a98d59e9f453129854bea61564ab38396a64063ab294be9f44f9a7d5400acd5662b2c396a64153ab295929f45312b2158e9f55632b1400a4eb163ab1115aa553e32b0cf8cac35612b046e4ac026b2afcab6abe55e87053ccabc1bd2aed574a0b5372ae4384ab855b945956e6a955b9aa556cab555a14594e23b15598928480a4e3d10829564ab1507001556023f5491c8544a6a9520126d4805dc36e010d55eaae0122ab4bb4aac3fc2aad554081554aaa000aaa71892a9915a9dd454aa9529e9de5522a8c6e4aa2550aa8153ea9e54e8311538a9b14d2a695329a21eb2a6134ca974d229d13469a21eb26887b2a961d02a554261cb50920607aa3d41eb205d03281850680154da00b4cf81206fa37c4cf0e647303971cb00445cea94549aa48eeca91173aa445cea911739b70686a90547a9f94fa2e2541aa0839aa810e5aa0151ca7910e001c00ca7c0be8008002a7b0028c600169960a3aa35518a8b5452a2550ea88543aa2150ea861d92a15508a8354107355021cb54029fd4fca7d4c3a9f02fa002000a9ec00a318005a9e94f221c003a60406401053c29dd4eca7553a0b9d4e82e753a00c14e6a7224da84c396a12508a84141e2e250aa85039aa0d002a9b4016a0c505a9bc00e00650729b80040010a4051c28c1454bd052028e1460a2a5e80222e7513a89944a76d5120b9d4482e75120b9d4e22dd5382885420a0f17128554281cd509872d424a20505a9bc00e00650729b800400150680154da00b4b600c8062030017851c06403101800bd4d8a6b5351ac54d22e74cd0b9d3342e74cd0b9d4d008551e821510e7c6533a1794cc6b15331ac54ca1cb5320b1d4c6a624fa297d4c2a5f530297d4bc1cb4fc09013eea5d4f727d93ea9f34fa27cd4b41cb4fc02154b89f3
 | 3 => 0x506801428000b506282d4140073d22da96d2b615b42641434a194c8a6413229905b3ad99622b655b22d8cea4a1c5b12d84e766785b02624b1eb5f5af2d296b4b5d5ae2d6d6b4b535aca841428b585abad4d6a8b495ab2d556a8b535a92624b1eb515a82d3d69cb495a42d0569ab474f52624b1eb4c5a5ad05690b4a5a42d25690b475a32608426b450c8aca9494a415a229d94949c35a1ad0962245952806756829d40722d004aeb3f59f2ce141c00559e831144a616512a47952461651298594e20c459e2cec6d6b3a59c88286f0b384eb031166e9e2002886c102b364392cd4a30a352422cd0a10b33058acc88a6aa0598acc0d7c020597acb8044b2d5962608426b2b0ab2709652b2a59494596525055942c9d64c10635f067164ab0b0121639648217591ac880222e7513ac8544ab2058f8b9d4482e75120b9d4e249758f2c75638b1b17128554281cd509872d424b1a58c88ac00e00650729b800400150680154da00b4cb051d32ab184c9ac5d62ca194c8a64132299058aac5162626f50aa85039a98c0e5a62d3149894c4261d41ca6e001000530a005588002d3069820fc801d3020320082825410a0750328145cea05173a814060b125888c853181cb4c5a6293129881712634b1e1cd4c2801562000b4c1a6083f2007003261832a002000a60140097e33aa5f45cea05173a5f45ce97d173a5f010614f041a700d6289842f2700a309c033aa5cc396196042ac31400b0e52fac353e6b0d5002634396b0f1202c353e6b0d4fb2c353e6b0e4f9a5cc3961960122c313ccb0c4f82c313deb0d4f325cc396196041ac313d4b0d4f32c313c8b0c3d025b800aaf2041a5dcceaa2542f266ca3099b33a9944106ae35858105614a44584ac213aa577041ac1d60c00551b80fd3c05164ef8c853be5164ef126d60a15a58228f1464b0351c9628048b0252300fd3a6b014af800d3a2b0057fabf55fcafd21b2bf0a0aafb57d2be487065157c2bdd5ec10a4de2bd538caf4579a5b800aaf201025dc8b299b28425dc87a97720a9944040af157802715deaee00cabb4c8a651325abb03b01474caabad326ab85752a1d3229904c8a6415d2ae857389bd506a820e6a63039698b4c5262531098753e05f40040014c2801455400b4c1a6080520074c080c8020980
 | 4 => 0x1e5af70674bdb5caa94033abda52c001457e0c45bfa49554a85e4ef177166a5185ec83917b05da18e0d957aea2304192917ac0241d5af554161625290641386b905ea2e40d52b9028b2f4c510bd2242288c626bd15e50900d84bd020208c0e86a09535a81cd62a05173a9d05cea05173a8145cebcf042af3810a89839422a4f8c89842f2260d6298d0e5ac3c18eb0d535af315a6b0e52fac394d6a150e5af3458eb0e52fac394c4b0e52faf314be98d0e5ac3c480b0d4f9ac354bab0d4fb2c393e698d0e5ac3c10ab0d5002c393e6b0d4f32c353d4986002aedc10a99b358aa48f8ca2542f2894d62620042af2d7940435e4af2167ebc74f2275810abc65e2801457e23f52b9aa53ba49b4ee9aa54ac67952a0105788afb2022f0d784a231202f0449423f5272f013041954ec86393849cd5952734a0abbf28b2ef977abbc21e9880994bbb5dd02713b4bb911e2ee13aa986002aedc10699b33aa894a3099b284266c8b2620041aed976a03f519aed1766bb24df188004055e5d8ab4d5be7c65d80b9d4482e75488b9d4482e75d78b1d75c2c75d6aeb15b27c6358a29d5b286a5d5872d4c81c3531ae794c2baa5d22ea54c0ba1567072d4c82c752e2d753ea9f35d42e7d3eaba75d3072d5aa4f35d2ae85748ba3530ae89590ba1567072d4c819d52e2e81590b9f4faae793eab9d5ce001462c19252badf94acb9b5cd2e654aab985cbae596d6aa15bdaac972aabd218ae5149e29c5c9ae494163015c88641386b9028b2ca5482a4a4e191b5714b8f2422de4102b8e5c68311718b8b5c52e24f0aa7c002ae2018ea923942e1ce50a925c32a48e50b70063ae0170a19d5c21e89706b825c0adc018eb8052c001462c0c45bfa49554a6164ef2df93bc91e5be83916f85da5bdade8f40b792592de16ee17b5bb2dd406401053c2dd14ecb7353a0b9d6e42e753a00c16e23712ee284c396a1253fa9f94fa2e250aa85039aa0d0028500016a7a53cadb800e0065070c040040010088b9d528a935491dd95222e75488b9d5222e75b80d0d6dea8f53f29f45c4a8354107355021cb5402a394f2b6e00380194f817d00100054f60055b6802d32c14750fa87943aa1c50da865434a1950d28656d83b15b5a85942aa140e6a84c396a12508a84141e9875070c04004001
 | 5 => 0x63a8bdc8b201901031d00401010100bdd8e6417639105c82aa3b14d8aed8e20a714dae558e0c6b637841887a9ba63706002f410163707658dab3863604808709ba3258600040101325b1ac06e1d963507658d29a71eb269587497d173a6887ac9a21eb26887ac9a1619b1a03389c0456319d0d4c66358b194cea9730e58658626b0c5acaf31746b0e535ac354008171eb319033ab0e5cfb1847acc631eb31847ac8171eb318810ab0d50031847acc5f1eb317c7ac8171eb3180106b0c4f5317c7acc5e1eb31787ac96e002abc83389774522a490d4a25358a66ccea6510ce31758b819262db1698b2a433d015dc106b0762c0e058ae2405bfa9058acc5262ab1518a6c526288a458a0c4f6270decb4ac4d619b131896c4a6249fac090398624274140ec4762330e988ac3a6228df1624c4420ab10d866c42620b0e18807ef61fb0f8b4a39961d30f404097722cb0f1874c3b61d30ed8746510102bc5872c3861b9fbd86cc352d2b0d1866c32618b0c185e92d6170b9d5222e758f8b9d5222e7616917d58045f61630ad85492d39424a58548a7614872d5aa26456a30755a4c28610b09d84cba960f072d5aa45f5d2aea94c2a5f612ae8d4c2b9f612072d8465366112ea5842c20569307d748ba960f072d5aa4f35d2ae85748ba3530b0754c2ba260e00149d61c3562300d586bac60db069832b99560b06150ab43600305d74ec162792e8182a4fb60a304d4f217d55f8701482b44354ae41736ab75209359820c122ee1b701883cf1e7067582233f608303d81cc0d002b030862b873bbb02ceeeb875902e1ceee6e7218b0158144f3604b02180e4e76031b9c862c0556280149d619d6022e6173486a52b300d4ac7726010a7180246d6002ffd3d46dc2142ff95461af5feaff17f6bfa5bf2fe5432a88543a869432a1a50cafe172cbdf5fbafd97eabf45452fcd6fc75250e2fc9420a145f8afc17cabed5d52fbd7dcbed5aeafb14fca825f5afa96bab5c5aaafa57d0b5c5aeaf9d420a145f32d796b6b5a5aaad516a6b4e5a4a801420a145ac2d5d6a6b545f2ad516aab545a4af914161625f187097a8ab75cdaf897c2ab7520aad97c0bdf33aaaf49e6b535278a717267a25bdaac972aa7c002af7833aa924352a48ee4b874352a490d46dc0ceaf75546372
 | _ => 0
private def planRawTopG18 (i : Nat) : Nat := match i with
 | 0 => 0x1002c00c08b00380042da00200084f8006002005801800a073003800400a16d001000598a00509a8008002cc5002a6e82141a204e0404214cc400cb3118d4cc408080c45ce00e6618008016006006001c0020080010005984002005801800a13f003800400a16d001000427c003001002d3020050018008016981002b3041f6cc004cb2fc132cbe04cb2f813265965e83f81f0cbc65d813c0ae08c2e382340c8960001002d97404f02b82300a05c7046819014c41f001002c00ccb902f01bc0cecb865ba61000e001000001427e007000800000acb60ce19e196a65345632d10d4b17358b2ccceab4c19a2d1d7d8cb25f62fa1840b555702d254d6cb1189b2c16b2a425acad55746b49535ad1d400caf0cead55746b495cfae5174eba064eae51598cae042ad254d6b475002e51936ab14f52ac5692cad041ad1d400a424f52ac5932bc664c2f18f409d918994151586534561c8514e6a93941458d62bb31898600626cac18999e514e49b3940c84d629d918984191589d55acb2ad14ecaa39432a4d6233a2798cf09e6ca8279a5e173e99c653a5e158e20a0638bd018eca6063a5e194a33c5000cf16aa23c042836410aca40428cf19462f46510bd13d49d10ce273d1484364521aa50d45163589414cea9cc0ce31b17d843845232850d4ca0358b27ccea0190ce31a83381010ce126d0d43213588bdccea20a0ceb27833a2f40ce8cf174e97864e8cf159823c042b27010a0d90428cf19362f44f50bd16929c6041b2681061a20418bd19320d964c0364f40c970621aa50d451630b21c8bb892543d21c90fe31c0ce861c33ac960ce926cc2c679453126d29ec95062325018835b0620c84bb849b43d0c850fec8c040861c18835b040b22d926c8e649322d922c900d606dc452c8f0d61770ceab955cab23991ac8c208861c62435b20892108b2c8b6452ce13c8c890419458d6250533aa1c990ac7922cb1e4a2c4040428aec10ac88042926d90e32133a8c84d52217041b2181061fa0418c8590a2f722c8bdca2caac642061c950aab6422e9d9064842420419904c7d0100aec1061fa010320590028263f8a098fcc7d0ad0aec0821fa0ad0a098f810608331ed3aac7a0101414cea43622cb1e58e6c7863931e082abb30418600106c770418c858ec2f7
 | 1 => 0x6873434fded0d66b26887b23d86658008002cd5029812533c04a0260e5805200200084f80a8053024b35187404a0260e58702d0c01f8bd047e2bb01f8bbc8082ef1040bbc5760311738039a160020058019a0a0070008aa40040016850008016006002880000e0010028c0800400109f342407ed0810528cc808d07104341c576d0715db41801e145017b41400e0010a10008002d04001002c00c200003800400aa0a001000427c162001002c00c2b8010340c078a3101bb408068d0201a1ce0068d010a300c0396ccb0010005994002005801842200700080a400400109f0ae000400b00300141160070008014052002000b31400aa0a001000598a00551d82701b203f05382705daa3217680dc5da0a70188b9c01ccd1001002c00c02b0038005996002000b40000400b0030014554007000801405200200084f8570002005a60400a2b8001002d302005065b3bd9fecfe67e84e59f8c6a67da6ad9f69ab67d0b9d9f2ce167c07359ee1cd07687341da1cd67b00fd3f845667a80f0b1ccf467983659e60d967902719d62fe678a718bcccc82f30688bcc1a2678020c176cef67702f99da07b05d905417641503d820c176cef67702f99da07b05d905417641567602719d628767504e59d2ce867386019ce18067300080160064c2001c002302001000530600200595c8c96ce566f26bd8d4cc7049331c124625049058c27e00700081c80040014b00008016006045801c002ce404e10e19c65c117f16d99c643866f10e082e15f00100059b800200580180e6007000857c00400167100800f2ce167001ed9becde03cb3740f2cdd2df8008016006039801c00207200100059b800200595c99b604c66d1fbd9b2cd700b33619ae7ef66bb3593443d91ec002000400166a814c09299e025013072c16d001000427c05402981259a8c3a025013072c38166982701b203f0c002719a4bb366904e59a41800188b9c01ccd1001002c00c02b0038004604002000b34000400b003001530800700080142be00200084f999e09c66708f1360bb366684e599a180666860199800f0a280bc056007000b32c00400166500080160064c2001c00200509a800800213e0ca8008016006001992d992cc84d7b1a998e0166638058c4a01600905180601cb0040008002cc6
 | 2 => 0x6a7133575a67524db53499a0c75d6b535aa0d4f6a7133575a67524db535a9823f4438c49a96d381e5b529a92187557b4e1a900020058018630007000b4d400400153d0008016d44041a13417cd3369934c5a8ed316a3aaada8ed46536801c00230200100054180020058018608007000b51447e50819211a89342a619214206425081530aa40040014c18008016006108801c0023020010004f020852e4b46da344cd68c82f8b92459190b46d10600200580184220070008aa40040014c18008016d441dd01307687ef687b509a60d436a11fbda84cd64d10f647b014200100059aa053024a67809404c1cb29bc00400109f01500a604966a30e809404c1cb0e05a8223f19e0b7430e23f6a00c71a801876a00c300622e700734fc00400b00334d800e00169f0008002d3d001002c00c00518c001c00200510e000800213e69e08fda7633a5510c71a74d3869d061da72d3869b803c28a02f69b001c002d350010005a680020058018630007000801455200200084f82fa00200580194dc0834e58b51a66d32698b4c1a62d30555b4c1a5e146018072c284002000b41000400b003341400e001537800800213e5370008016006002a9b400e001002a9bc00400166280154de002000b31400aaac01f8bd047eaab01fb4b9540d2e555b4b9a5a0311738039a16002005801860800700085080040016960008016006002884400e001002a9bc00400109f05f400400b4c080154dc002005a60400a46168db4ada54d2910434a006ed27176349c5d8d26173b4959ded240e6b48c39a1c90e6872439ad2211fa21da42d2016a1b09a3ed1e17a34785e8d1d01fa7f06489d311e33cc078cf306cb3cc1b2d1c0429725a36d1a266b46417c5c922c97248b20be0429725a36d1a266b46417c5c922c97248b2d1801fa7f0822d171040eada2cd1515db454576d14001002c00c2000038004552002000a83000400b3998081a2607b51880dda04d126813448e70d126888aa800e0010af8008002983001002c00c2110038005a2003f21e8bf854c3242e08bf887a07b21e8bdc604002000a58000400b003022c00e001181000800264004182ed9decee05f33b40f60bb20a82ec82a5e1001002c00c08b00380042be002000a58000400b3998e3c098d0f3f7b369a1a034
 | 3 => 0x8c080040016ca84699d6d946c3b1f5b26d326c92cbcdbad846c88008016006108801c00215f00100052c00020059b30138d9066f360db08d8336c360c3f4d8f20b81d5620007000857c0040014c18008016006039801c002aac0dd0bd04baaab0dd3639b1ad2e555b4b9b180311738039b160020058019a0a00700085080040016c50008016006002a9b400e001002a9bc00400109f3624234cce6c4361d8fad8669909e965e2816c2361401e145017b41400e0016658008002cca001002c00ca6d003800400a1f9001000427c213001002c00c213010340c078c446c2360db04d836c1360426ed800a300c0396ccb0010005994002005801805600700087e400400109f084c00400b00300153080070008015990020635192c02c64b01a00dc02cc6a00b31a5afe2e7635192dafa1cd6bf0735afa1cd6be873538c020664008034402006c80f0344cc80d126d9ae41ba6be12581b21ba24db5f0eb0d7b06c83642a42b30d21cfc3442b333f05486421a40d10689af402017b820c3440202f880f0aeccc82bb26d803264b635192c20264b05380dc202c6a080b1a42da002000b32800400b003003000e0010040008002d7915999c08a2d786b899c06427346b7b5e014ed77001002c00c2110038004552002000a60c00400b2b907a1aea1756b531a9ad4d766ba8bddae81010b184fc00e0011810008002960001002c00c08b003800537464b20b808020264b2c480ddae6c6a6b9b1a42da002000a58000400b00301cc00e0010390008002a2f159b339ae4aef6b8b5c030ed6e6b7b5b814ed6d007851405ed360038005996002000b32800400b0030c6000e00100280a400400109f0ae000400b003000cc96d6c66435ad8d4d6a00b35a5ad0d6700b004828c0300e580200040016820008016006006001c00216d001000427c162001002c00c00509f801c0020054dd192c344020080992c5da03766231a9988c690188b9c01ccd1001002c00c00c0038004010002000b40000400b003001427e00700080142da00200084f9accd4d6b29159ac8d386b1b4c9ac4d6154f3581abe2e76af346daba1cd6ae07344d41cd1350735ab62dd56db569ab2d546ac355daac33c6aab551aa623f443926949c20a68f0b51a3c2f46a90b51aa20c75d6b535aa0d4f
 | 4 => 0x2f880f0be22465d980802720200c000805762080c004e43007e809a8008002d04001002c00c02b0038005996002000b7ac2f67891d88eadbd478924db7a5bd03ab15db79c00400b0030c1000e00169a8008002a0c001002cc8e18a6f206a5bcc1396f33795bc83216f18600cd09840038004552002000a60c00400b003084400e0016698081bc40830c00081bc22086f004e5bc07e809a8008002983001002c00c08b00380042be0020009bf4480db9012377d714ddf5c73779b9cddd3130bf05ceddc012376c39add90e6b76839add90e6b7604806c21201b096f66c24f22d1c65a7a016b2f344808876eba9396f6d1e4f2375865add516b37505babad24d3560674d5819e374c936dd219d374447e5c91921b084146c217a37405ac5c9190b724048c910123245714c915c7373db9cdcd313373000400b003341400e00169f0008002d04001002db860836e582f971e2fc1aa1e15b82dca6dfb725b901400038004604002000a83000400b003084400e0016e388fc64223f64788fd91ec8f1908c85b8cb825b70008002a7a001002c00c21100380042be002000ade407e0bb17f324592ac911adb714c4c0bb17bb71000400b0030c1000e0010390008002960001002db860836e10b5171e2fc1aa0d4db82dc06dfb6f96ea146018072c284002000b4d000400b003341400e0016db000800213e6de8008016006002850000e001002b24047e33c16eb23c47edbc647b50030edbc5c100c45ce00e69f800801600669b001c002d3e0010005b76002005801800a318003800400ab6e001000427cdba01fb420414db964ab6e06b6db7313341c576d06007851405ed050038004284002000b41000400b003050000e001002b6d800400109f058800400b00300b567ec44593b40db3cdb5555b6d1b362810fd2cb5b66b67593b6c9b602e26d88b89b602e26d836bc048da159fb68561e9cb17a36913aa0d906cb6b9b5ada96d636adb54da933cb6a05e82f46d3b69882284d6d2a90d61e9cb3cfb691b460d92c5963807eda203db684078da137bb6841b2da017bb67c044d83593b60db3cd9d555b671b361fa0fd366962000700085080040016650008016006015801c002d990dd35f1b30aab0dd126db2eaab555b659b18a6f00100054180020058018608007
 | 5 => 0x8099246b6c930fd31fc202c690b68008002a0c001002c00c21100380042be002000b905c807e651438fda8ae3e5141f8952a7e251438f400400b1cd0e006f8c331beb0e872ce381cb8dfdc783a80261f69c76e3a6a1b8e4fde7da3f79f6870408b00380046fac3a1cb38e072e37f4cf0e006f8c3371bb0e9c6a5a52db0081c6c5a571a9695c6a5a50390008002cd51cb8dfd33c3801be30cc6fac3a1cb38d058eaa21203591820d641e7b8cccbae3218634e05cee3112038c039ae2e0e6b8bc39ae2e0e6b8b458ed58163b561800d584f32d25c529ea196b8b058eadb715aaed800d564f338a9c52e28196b89c686c2c7133895c44e254bc3890cf2e2371138845babad24d3560674d5819e2e4865abad24db8604803cb1200f2d8203cb1e7b880cba745186387c00400b00334d800e00170f0008002d34001002ccb608570eb871824d381b2b039c36e1a70cb860cb43180038004552002000a9e800400b0030c1000e0011a10b749362dd0db8b7436e1b724d926dc2e4e71158008002e16001002c00c30400380046040020009b7047e5c91920f2c6383cb0c39e386185c9190b85400400b00321f800e0010af8008002983001002cd86b7b70a0a21396dff709861db843af7090aec7560f65fc0a21c226c517138405c46c51711b15c1e2405bd2ded6f4bcd5238cf06f09e417a0bd1c1ce0d704b831c16e0a7049db5c1033c19e381dc0c3124583815c08bcd523b80c6f0e0217a1e7cd8423f5b202f96f42d45bd38056f42f46e80c85c000246fb0a21becdff3fc061dbfc3af15d8aedbfa2000038005a7c002000b41000400b003341400e0016fe0975bdedad0c38974cf2dfb0c3861dbf44a210e0008002a7a001002c00c87e0038004552002000b7e41029fc07228cda18df869c3454948a3f104379c00400b0030c1000e0011810008002983001002cc8203f6d101edbec2086fb37ddbec2bb6fa8bdcb6e2000038004604002000a83000400b003022c00e00101e020c27202009b8081ad020809b84e426e7e86fa0b9c2720206f90735be61cd6f90735be41cd11e020c07808306c820c5e82d406c80f01b22466f88975bdedf017a0974cf2def6f737b45e82f46b905edaf849606c85eceb0d7224db5f01b20d96c4020c64208506c820dbd82d4
 | 6 => 0x18072c00a2e709005a417619c03c85a49084840831054240cdd1530c4cb1619c2c60671c06b953cf9e80b1624603d867199016906685a4f3eb382c5891819a9b62ee06758584f35d68674bb85dc30b30b0bb8bad242021575a0c72e48214bb8e4e24211649082a6083020cb9208505d820c9080be08301ec20c41572e0671cb416965605a581c4e972d8ff1cb47e817f06705ee19c2e086709365dc19091645ee4155d985a43001690d105a4ecc4e972c8ff1cb07e871313cccf24f326993cccf26163b6b95ccf2c2c24d031c9360c7235031ccf2e5624d99d493646a192021464208515302149364cd19082f864245966f05a58d46490491924f0ac9372ab1fc124c6972a1925ca619c0809925ca4c93728b1fdca0c6967185a59bc16920b85a464248417b905482ecdd24d067499a19d24d86749365dc33cb0b0936bad192021417c0851908214936e4e19091646422a617f020c0f608317b820c6420be17b81ec5ee415242031175a19d2e483109084842ee2eb49085c924d067493619d23506749365dc33cb0b0936bad192031017c0c4190831064248424daeb46425c9726831093619d19083109084842ee2eb49085c97278b74cf234324d8b74bb849b2ee126cbb8bf672688fc9362dd19088fc9083212421158908321083020cb9208505d820c908e4b083105420c5c119202146420851530214936e4e19091646422a617f020c0f608317b820c642e4b17b90545ee5c172689749364971908974c2cdfb2420c84908e4c6ca020c64208517b820c908e4b083105420c5c16ca00fc64223f17b80fc20c2fe0830bdc20c2f7090008017608303c808020c07b0903378240cdd17f020c5ee0832e0820c6420be17b81ec5ee41567180819bc02020b80805ee07b20bb37882ecdd6ca06e864225d17b86e8bb8d7c083392820c2f77240acc5ee17b20b8acc240e49242069024041772400805ee08320b808020c07b0903378240cdd66405a58d464900b19246a6c936c131fc02cc694d10f59c6a5a56be87347a83d61ea0f587a83d64e305a59901690d105a45e8b3806c89183449b6723b0e9c885a52350675c885a57231695c885a5722b0e9c845a51530215c885a57211695c845a5721b0e9c6c5a52e0820dc845a571b1695c6c5a500c99258d4649
 | _ => 0
private def planRawTopG12X25 (i : Nat) : Nat := if i < 6 then planRawTopG12 i else planRawTopG18 (i-6)
private def planRawTopG0X25 (i : Nat) : Nat := if i < 12 then planRawTopG0X12 i else planRawTopG12X25 (i-12)
private def planRawTopG25 (i : Nat) : Nat := match i with
 | 0 => 0x1002c00c2aa00380040622e700725e9cc200f0a280bd2b8146018072c00a03117380392f41470188b9c01c97a0a3b9e85ce046022871c39ae6e0e6b9b839ae6e0e6b32c0040016800008016006155001c0020290010005cd800f0a280bd2b8146018072c00a03117380392f4e61007851405e95c008003c28a02f4ae3a8c04cea21893a840481f401104b804012e0103a8044a29674fba79d3ae9c74d84948221ba208ba6803c4c374cba49d3013b330844c044af8011078802ee9774b0781d2a10274a042d358e934d6042402827f746ba49d16e917453a41356e8f3258424028e8e746ba31d161027453a25356e894d5ba205cee870dc39fc39ad5c0e6b48c39ad230e6a65c00400b003084400e0015050008002d0a001002c572e86742ba11d061ca17107285c4e7217139c930e08b00380042be002000b31800400b003003000e0017410b9dd02241134073438e1cd0e3873438e1cd10e0008002cca001002c00c02b00380059960020008c5c5cee8012939fc39ad230e6b48c39ad230e6b9f800400b00300ac00e0016658008002cca001002c2bce7573a39f5ce6e7217139c85c4e7117139c530e07300380040e4002000b30800400b00304fc00e0014d30f807aae7c73d803c28a02f4ae05180601cb002b9e85ce13d022871c39ae6e0e6b9b839ae6e0e6a82800400166800080160064c2001c0021350010005cd800f0a280bd2b8146018072c00a03117380392f400d173b9e429ae780e6b3dc39acf70e6b3dc39ae77001002c00c984003800426a002000b34000400b4c085180601cb00280c45ce00e4bd398401e145017b9d9ceae740ae39cdce42e27388b89ce22e2738a61c01800700085b4004001661000801600609f801c00203117380392f4e61007851405e95c0a300c03960050188b9c01c97a0a380c45ce00e4bd051dce02e773780d5cdc1cd7368735cda1cd7368734010002000b30800400b00304fc00e0010b68008002e6c007851405e95c0a300c03960050188b9c01c97a730803c28a02f4ae004001e145017a571cd6e683008265cd4e68734b9a1cd2e687338735ccc0fb027024009e057046171c11a0646610008016e6572fb9781de050732398cbece62730803c28a02f730397dcbc0ef028397428c0300e580145ce146
 | 1 => 0x17107285c41ca4c3884400e0011810008002d2c001002c00ca6d003800534c3e01eab9f1cf600f0a280bd2b8146018072c00aeab17392d45962e30e689a039a2680e689a039a22b0010005a7a00200580186300070008870004001736003c28a02f4ae05180601cb00280c45ce00e4bd08485cee311753aa039ad5c0e6b57039ad5c0e6ba9c00400b0030c6000e00110e0008002d3d001002d302146018072c00a03117380392f4e61007851405eece757bb35d98eac1358b883942e20e50b88394987682801c002a6f0010005a5800200580194da00700080c45ce00e4bd398401e145017a57028c0300e580140622e700725e828e03117380392f41477410b9dd96241134073438e1cd0e3873438e1cd0a10008002d2c001002c00ca6d00380054de002000b9b001e145017a57028c0300e580140622e700725e9cc200f0a280bd2b8010007851405e95c76505349662a77648901d42024764020dd9008376388d8f32ec6762bb11d86ec23640c484ba31276082f1d807c275d8a245182f275f809099402475f0079d7a27e75e0bc5d662f008980895f002275b809851ceb575d8a0dd742ee75c8bb1d7002075b8099d6ceb575a0a0dd662ee7590bb1d642ec7588b9dc6224c7540735d601cd6ae0735ab81cd5100008016006182001c00221c0010005a7a0020058841d5eeae756bab04d62e21358b883942e20e5261c4220070008c080040016650008016006015801c002eab1738dd85962e30e689a039a2680e689a039a22b0010005a080020058019a0a00700085080040017550b9dd522ea7540735ab81cd6ae0735ab81cd7538008016006682801c0021420010005a080020058ae5d0cea47533a0c3942e20e50b89ce42e2739261c116007000857c0040016800008016006155001c0029a61f00f55cf8e7b007851405e95c0a300c03960057410b9dd4a241134073438e1cd0e3873438e1cd10e0008002d0a001002c00c2000038005414002000b9b001e145017a57028c0300e580140622e700725e80582e77438949cfe1cd6918735a461cd6918735cfc0020058018400007000a82800400168500080169810a300c03960050188b9c01c97a730803c28a02f0153a19d480b774187285c4e7217139c85c4e724c380ac00e0010148008002d00
 | 2 => 0x730803c28a02f0153a196ce22274187285c4e7217139c85c4e724c3822c00e0010fc8008002f14001002c00c98400380040622e700725e9cc200f0a280bd2b8146018072c00af13013010462415a20882c40481550113c480401711128bdde20f117880698f3617136380fc8224391ff3c3de1c4177873c34048439786027050e03900f3c2c178f0a00f0bb45e02ed330846804414a00bbc2403cf0800bb311d2acc474a3c1d35815c00a0bdde0c4177828bb45dccc47452bc58d2eab17394485d42680e68b8c39a2680e689a039a302001000541800200580184220070008c0800400118b8b9dd0042473f8735d601cd6918735a461cd4cb800801600669b001c002ccb00100059940020058ae5d0ce850f83c103942e27390b884d62e2739261c11600700080200040016820008016006006001c002e8217391404a41c70e689a039a1c70e6871c39a15f00100053060020058018116007000857c0040010450b9de06f0273c0735ab81cd67b87359ee1cd4b7800801600618c001c0020290010005a00002005a60428c0300e580140622e700725e9cc200f0a280bdcece7573a0571e02e7217139c45c41ca17139c530e07300380042da002000b42800400b00304fc00e0010188b9c01c97a730803c28a02f4ae05180601cb002b9e85ce43f0a6b9b839a1c70e6b9b839ae6e0e681c80040014b00008016006039801c0020720010005cd800f0a280bd2b8146018072c00a03117380392f4f0012912e0590eff163bb244804c8042bbf8624efd12dbbf1dccefb77d3be5df0ef7153831c954ef6179bbd494eef419013d5de6ef21200c486e4ef105e3bc051aeef7773b91dc6ebf01210446d6eed0a6bb9ddd8ee51b3bb91dd6eea6b0bba5dd0ecb112bb9ddccee51903b91dc6ee2208bb85dc0edf173bb79dbaed10e6bb7039aeb00e6bac039aa8e001002c00c87e0038004456002000b62800400b76dbb69db2ed876b9c4c5c471317109ac5c426b4c38c1000e0011548008002d04001002c00cd050038005dac2e776a8d11da81cd17187345c61cd1718735202002000b4d000400b00334d800e00169f0008002ed3173bb488e0ed10e6bac039aeb00e6bac039aed0001002c00cd360038005a7c002000b4d000400b1083abdd9aecf75609ac5c426b
 | 3 => 0x7a59025e943237a4bd20642f47192010cf364097a31009e8a22530912708fe1a67a23d0de84f417a03cfde7c0ca79ebcf1e763f32658311e74f3979c3cdde6c08879a8fcde683ec14e8205b70f337991de9e622e73499f31e601cd76e0735e5e1cd76e073551c00200580190fc007000a16c00400153d00080168f878d3c64a3af2e3898b88e262e21a40b88e26987182001c0022a900100054f40020058018608007000bb585ceed51a23b5039a2e30e68b8c39a2e30e6b4d400400169a000801600669b001c002d3e0010005d542e77548ba9d501cd6ae0735ab81cd6ae07354400020058019a0a00700085080040016820008016edb76d3cb4a1af2c1358b884d62e23898b884d6987108801c0023020010005418002005801842200700080c45ce00e4bd398401e145017a57028c0300e58015d562e77958b2c5c61cd13407344d01cd1340734552002000b6ec00400b0030c6000e0015b70008002e6c007851405e95c0a300c03960050188b9c01c97a0160b9dbb825273f8735a461cd6918735a461cd4cb80080160060a0001c002db60010005a14002005a60428c0300e580140622e700725e9cc200f0a280bc4262527950b1c6d82400ce0215e52085096820db962f324a9420906f287938dd06262400ce0db490a0bc240bc9847c43d7928db43380240b48eb166214d1019589e4855a791b4c1e440830b4957564c14d110941c90243c790b4c1e3af200fd3609e3e0262cd9569e3c55578e9565e380206ce3609e36f1a78c8d45e307131710d205c47131711c4d30e3040038005a6a002000a83000400b0030c1000e0017558b9c6ec4341718735da81cd13407344d01cd1548008002f17001002c00cd050038004284002000baa85ced5e13b3c5839aeb00e6b57039ad5c0e6a65c00400b0030c1000e0011810008002983001002c420eaf75703a5d5826b17107285c41ca171072930e2110038005996002000b32800400b00300ac00e0017410b9dd9648f13407345c61cd0e3873438e1cd1810008002d8a001002c00ca6d00380054de002000b9b001e145017a57028c0300e580140622e700725e80582e76928329e2a1cd6ae0735a461cd69187352de0020058018422007000857c0040014b000080169810a300c03960050188b9c01c97a
 | 4 => 0x24d0705e9af4c7a59025f1c23630b8c408dc49c7c6be3117a54a70d9525f162767c53e25f10f3c7c38675f0cf8527893f9f080ca7c1bcf1f043f32658311f02f807bfbdf89fa2e77b09f0dec01cd7580735db81cd75807354400020058018608007000b4d40040015060008016f7d7be3dec9c4f7a1a40b886902e27bc8b8869098743f001c002d350010005c2c00200580190fc007000bde05cef774953d8c39aed40e6bb5039aed40e6a16c0040017bb0008016006117001c0029010010005da62e776f11c1da21cd7580735d601cd758073551c00200580182fc00700088ac0040016c5000801664117512bc8be3731638c4c18e36c06385e410ae1d22e3dd4a30f741e6bdcc9dcf721638c4c6e8f711799255ee048328412506e8f6f12012406daf6e1290c34ace3682b10d98e8a2db0428671edabd2129091d1324952843db0e8a2317b58aec7f82330a6bda8ac4f692ad08c5ed0355041b7f87f8f6776d3cb5ecced71358b88e262e21358b884d6987108801c0022a900100053060020058018422007000bb585cef657b23b5039af630e68b8c39a2e30e6b4d40040017b100080160060bf001c00222b0010005da62e77b09369ec01cd76e0735d601cd758073544000200580190fc0070008aa40040015060008016edb76d3d7c9eced73898b884d62e21358b884d6987182001c00221c0010005a7a0020058018630007000bd7829a04315381046240e412002c4048b14041869846c3217aebd7053449c7a68698f3623f18905c444a5387880bdde201a63cd85c4d8e03f2088810178f5b179bd681784a414492905e408101204e803cf5a05e3d6403c55e1789579d3011a0113d6004cf577ab0bdde0c4a41419579d16bb63f43a085ce450129071c39a2680e6871c39a1c70e6857c0040014c18008016006045801c00215f0010005d542e7718bd55d501cd76e0735ab81cd6ae0735440002005801845c007000887000400169e8008016210757afe041ef541358b883942e23898b88394987108801c002a0a0010005b140020058018400007000baac5ce51217509a039a2e30e689a039a2680e68c080040015060008016006108801c0023020010005ea623625c098dea41c12640c486e419d6cc0311ea23102373d41e9ef4e24d0705e9af4c
 | 5 => 0x6393ec18e4e27f11474cea51d7d714344a40430428a7010a51d7f09435f5650d22c912862a29118981046263d12798ec818e3b1042910433e4507f0009033834c2ee11388b244120a85c433e43c7f00bddfc049c2ee06988b217120a94744ec1c30ce870433a51d2ee1389fbe51d18794344a4192042810c10a51d7ef14348b250d29e912829a291041810410650d7ee9128a7044a20abf709b43367ed898df84504279937c9e44fb218befdfb476d7ec3f65fb0fd77e13f59faafbf7ea3eb1dbafd37e919e5fa43431283f449e4fac7e83f3c4ec76d7e719e5f9afcc5cabf11f967a37e53f248e0fc87e3bf188e04f3218bf11f8afc426a0cbc5d4fb92383ee05d419d0639e8ca547a377e3f0c5d42637e107044a04fb279940c18e29c0cebeb1dba6797e03f05f80fbf7df0d0c4a0fac7dd9270498fbd7de126df78fac7dd8b7445249c7dd0cbc4ecfb926d3ee04ec7a37db867433a0c4204bed84a46797da926df687a37d9bec8f406c47d8bea8194fa913b3ea01946c41f983101886c43cd3ec04a41c1164010c54e29c1638390480faf04292704b649b7d6beb9f5afac7ca1271e9a2dd153869846cfab7ae8c85eba49c7a68698f3623f1893ea85e6fa922e3ea05e66c41b09b11de60c4120036c178f5b179bc2c17866e77719b9f4e08101203a429a49b7d30c85eac6c41ad19b9f4afa412310f833e2900ce05683383b20ce8ec410a45104191002d643f7d180882d244e242110482a44066e90e42d64377d1905df461a624205c482a43966e9434194192062010c18850d2421475f4450d7d0912829a291041810410650d7d0112882a44a78890f804c290010056804044a7cf90f9e1e43e66ea6887acf9e2d2b9b839a3d41eb0f507ac3d41eb01c800400166a8e5c6fe99e1c00df186637d61d0e59f3a2e76af1171e2c1cd6ae0735d601cd6ae073532e00200580184220070008aa40040014c18008016210757be71f36eac0e50b884d62e20e50b88394987045801c00230200100052c00020058018116007000b9e85ce43f0a6b9b839a1c70e6b9b839ae6e0e681c80040014b00008016006039801c002072001000494625b7cd0cd9f322637cc0a9c6f44f36d68675f2e33226bbe59f2a4f30e0898df28f937c93d31f223107c83e3c936f50
 | _ => 0
private def planRawTopG31 (i : Nat) : Nat := match i with
 | 0 => 0x82d287a0b8a1c82dc1560ad055803c0187b23d882d41660b0cb482bc01a0ad05582b41560a8005829c0ba0a50510640f460a03b2827940e09d04d826063609704a42f05dc8b8653824c12208ec470240e6208d0452a84112086c3a821b0ea08437c820c100481035619a02607e39d81f1fbe07b03c2d28e6587503b52f810858f03a61d40e987503961d068c5e6cb181c0e1e0507ef81bc0d8b4b035619a02478038181a40ce064faf8188e9e060e40818390205f02e816b50e05902b2d2c0a98668008148e1e051027019004204d025812408e0442e78110b9e042030810407c0490190e598b468f0007ff8b8a03d01d0e6803400a9840058028012135003801805c02d00100040222e780e21782f024080d8b9e0362e78020b9c2a20bc4e8c0681d80eb1713fd5fe81cd80c872cc5b0180ae85b400e006002000c004001006801401800b4cb051c4ef01780b2c5202a3e178c83d9e320f680a404e024db2808c04039b0090e5c0204d40ec075a61c08e195001000405000509f802e01e15d0b6801e01c9a21eb403534d00c4d2402d3469a21eb26887b300a1d020020121cb80420607aa3d41eb205d032818014001427e00b4cf81206fa37c4cf0e647303971cb052028e1460a2a5e82901470a305152f49a61f0401e00d0051d3c0105ce9a61f026987c10031cec00a0030007ffbff902e81940c0f647b03d77fe802426a0071cd0e647303971cb01307023801bfbff006403101800bc28e03201880c005effb1ef8f59ff4ff91c73fe01ec3e01ef8f587beff71c23fd87b8ff57fa07347b23d81eb8f587aa3d47f9801000600200081307023801bf8df809037d1be3fc802201000780392b8011008003c01ccb902f25780ba05d4ae9211fccfa24523e85fcc4da27989d818e0ca042be81fcc4157f03c45fc02ea0ce894810a14d041be7dfc0f0f7d1b375f46252062053410602601014d84ec431065031c110fef649bfc5fe0fef7f713cc4a40c70a6821404cfed7f63fad8fefeb2ab867429a085013020c028fea7f4bfa021afe8634943467004319a0a70668fe729b0f448623b2063869862a3217f3113dfccfac30b1270cea1a622c830062a0c41899419fcc4d530b133ccea0c022c93889b4263279937c9e64e230b3f95fc84e27f194745d41c1
 | 1 => 0x1ea8f507ac81740ca0604240055b6802d33e0481be8df133c3991cc0e5c72c1480a3851828a97a0a4051c28c1454bd26987c105e82ec1fc75307e173a6987c09a61f041f474b07c83d872128cffe40ba0650303d91ec0f5e0f4160537801c7343991cc0e5c72c04c1c08e006feffc01900c406002f0a380c8062030017c36600d0d81d3c35c5cf0761f026987c09a61f0435873b0d586a434e1a50d1868433e0df0ce866c3303970cb857432a1930c8863c31a0cd0c5862430c7b10c2837c3060cd0c082ec17a0bb0bf85f0f647b1061546418151505f803401e00d05e82e8f647b106183642f60c70bc82ec01e00d00780342ec00b0ba82442e61710b77f3c2d87a30b528242d21670b20dec2c61607c60d59f0ccf10af85742b61580481cc42ae1550a9854410987504261d429c6f90a68528b1e13ac3384e429074b0a33f7c28a1425a51ccb0ea140ad3022117e072c3a81cb0ea13ec3a01f117169909e1cec0f8fdf02c815969613ac3384e0f0070309b84d4264a070981d4c25c74f0971d3c25a09109584a40f60785a581ab0cd01303f1cec0fa04e032008424e124550848c0845cf021173c24006108f84709021101cb2fa423439094617142321161cd016001428000b0b08581996007003029040200200080445cf08a3e3010858f004173c0105cf07e1738ac85e6a4c844c001ffe2e2808c04039b0880e597d210e009014801c00c04715c000800202c00280ac0169960a3c21a0d10857d7c2103a6f7b1f0bdec7c2ae9817420dc2301e80e87360321cb3168d1e000fff4c380b8602002000803400a2aa0058028012029003c0393443d6841269a1029a4811268d3443d64d10f661003a0404c06439662d40c0f547a83d640ba06503000d0028aa801699f0240df46f899e1cc8e6072e3960a4051c28c1454bd052028e1460a2a5e934c3e082f41760fe3a983f0b9d34c3e04d30f820fa3a583e41ec3909467ff205d0328181ec8f607af07a0b036d800e39a1cc8e6072e3960260e0470037f7fe00c8062030017851c06403101800be0f305583c39020ee2e783b0f8134c3e04d30f820ea38783a41ce0e507183841be0dca8c836c1b20d61cb83541220d3068833c19a0caa8a832418e0c43d8830aa320c0a8a82fc01a00f00682f41747b23d8
 | 2 => 0x10491c22c83338b1c58a2c30b18581f1849afc765a458070315f8af4575fcf15c1e4c3ec79315b8ad45662b11578ab428a1425a587ab0ce1b7108883c418fd60481cc42ae1550a9854410987504261d429c6f90a68528b1e13ac3384e429074b0a33f7c28a1425a51ccb0ea20b1040d693ca206c3a84fb0ea13ec3a16b91c195f1021e3c404fdf03d81e169613ac3384e455428f1548a9c5487a31510ea9efc3ab150139c53e29d14d8a642321161cd86d072cbfb0ee172251d30e0a48a58008002212002c52801622d11634f800e98101900421270922a842460422e78108b9e1200308a4c5204810880e597d211a1c84a30b8a11908b0e680b000a20000585842c0a0a003801814820100100040222e78769ddc0884318760b9e0fc2e783f0b9c4122ea8a3c3a44d2945171407a03a1cd844072cbe90e80a1c51800e0060170588004001016001440000b8a2c1762883a98a18b9e0ec3e04d30f8134c3e08a10e9628314089fc4fa27b13c89dc4ea27312c89c072e26f13689ac4d2267132898c4c225f12a8970f6225b12c895c4aa2530be894449e17f0be1ec8f621850cd892431224d0be82f41760bd05d1ec8f62185125892448e24505d85fc2fa0bd05d89080162410ae88fc47a23b11c88d94d623511988c445e22c32688ac45114e24d7e3b2d2227112888c440090398887c43a21b10c853b0ea216c3a8538df2215109279c3d58670db884441e20c7ef8514284b4a39961d44162081ad279440d87509f61d427d8742d723832be2043c78809fbe07b03c2d2c27586709c1e00e062010ff87f43f61f83a987d8f261f43a987cc3e21ef0f681ec0f0b4b0f5619c36e1483a5851c09c06401087a43ce1530f28480b9e1e22e784800c21e10ef0cec3683965fd8770b9128e2e2846422c39a212002adb401622d11634f800e00605208040040010088b9e1da77702210c61d82e783f0b9e0fc2e78758baa1d50e9134a5145c501e80e87361101cb2fa43a0286b6e003801805ca6e0010004058005536802d32c147873c39a1cac18872074cf7e1d5871874e1c50e1870437e03d01d0e6c3683965fd846872128c98701729b80040011090015a0a00b0b085814de00780726887ad0de4d343753490904d1a6887ac9a21ecc3707410db86d072cbfa818
 | 3 => 0x1c0c84241f20e906c83241715b8ad456e2b520a8d948264111a68d29696348c338d1c42220f10681380c8021207903443640b0f1173c8105cf0f1018480e4044f38c7872e31d20190025245c51868c287342fe0058f2802e3fe4e48ff001c00c3068fe8008002011173c7f23f64338fd47e45cf197173c65c5cf1f88bec7de3ed1f54a60b8a3231900e6c7d03971f38f947c63e00070030c6a3de00200088bc00b1ee005a65828f1ed8f647aca6b1ea8f4c5404e7150139c7a226d1e78f346463201cd8c7872e31d0ee172251d30e31a8c5800800217f002c79401622d116479000f00e8e0c17a3c71e20eaa68c7be3d61ef8f587bf0078f08e823c11df8ef47763b91db8ed476639f1d8134c22e3af1d68eac7523a71d28e8c74239b1cc1eaa06639f1ce8e6c7323843d68e58f5a3843d61eaa0663951c98e4471e3843d68e08f5a3823d61eaa06638d1c58e2470e3823d68e10f5a3823d30a185f63804e18dfc6fa37b1bc8ddc6ea3731b88dbc6d88631b58da448e3671b28d8c6c222b1144538e658751af8d710ce35b1ab61d46b18751ab61d46aa3531a88d3c41e20c7ef8d34694b4b1a4619c68c7803818afc68a3425358d0456a1f63c987d8f262b31368cfc67a33b19c2d2c3d58670db8cd8f1e2027eb0240e6221f10e886c43214ec3a885b0ea14e37c88544249e70f5619c36e2111078831fbe1450a12d280445cf19a8cc8946331196173c65c5cf196173c6563291938c90b9128e2e28c8c64039b18f0e5c63a31a22c8c6001c00c31a8c5800800217f002b4d80169960a3c55226918a28246244e67bf0ea9efc3aaa86857462230f1868c287361b41cb2fec6104d29454c38c1a306002000884800a3180058c0c28621c003a60406401087a43ce1530f28480b9e1e22e784800c23051810cec3683965fd8770b9128e2e2846422c39a2120028c6001622d11634f800e00605205f40040018b48f5a300c3a8108b9d3443d64d10f593443d68bfb0cd86316c8bf45f62f917b8ba45ce2e917a80f072e2f2fc78bc45aa2ef1768b945c62e517540b8f5a2e91738b945c61bc3d686f0f5a2e03d640b8f5a2db16f8b5c5ba2d23d68b48f5a1bc3d640b8f5a2db16c8b5c5aa1bc3d68b48f5a2d23d601700162d047002213c8867167128c5984a3165
 | 4 => 0x9850b7818f3099844c1e60c50d2b511645fb3059820b544a53039814c066010b897f87561c61d37bd8f85ef63e15b3c2ce5fd2fd257cbf25f72fa97cc2e092cfaf97c09a61172f797b4bd65e92f39792eb25e32f0977872203b2ee976cbb25d70c79752e625cb2e997440020212e79732e6e5ca92596f2c5e5c887233ac002020455971cb8a5c32e096fa4965bc92596e850c2fb2dc1e94b6c8f32da96c870e5b12d796b4b565a92d39694b465a03111884b3d5432ce96699e005c00576591925992cb2194b2849e19d02211a65932c8963cb18f972c596203025864840bb90d2585280002886c33e19e0e083146240820ce08688232c1191cb004912bf95f320053c02695eacb87fd2bc95d80244262220e24ae841d2b90e103903200e495c4ade56ca5210b4ad65680ba11291525660db95927565626b195802160422e78110b9e0162e78058b9e55e14d957053655a2c89564aae554513954821603c1cb954096e54f2a6952ca925472a28b5ab5e0221cb20b4a8654129f94f32d653b29c94da179fea1cb94d0b3a53329894bca5a52b2949491461fea1cb94985362f094f9491462522508948116405c00594788d886528e946ca3251728a0d68a9e5123389444a1e50d2859424a0e5052810d588d8909280002a8de4fe0c993f42dc4a008493e831410b27c93dc9ea4f327893bb1c056442993b02e829b27593a057400615c15b49cc5a32720ac8a702b20b1938c9c24df26e0a8c9b64d926b11b49aa4d241815110e00080050be0098088312020009013a022934008041222593380ec04d266932852a4c8c6a32200524c7262893c9862b5260173c1d87c09a61f026987c125f883c97a4bb25c92dc96a4b325892bc95a4912550e5c9524a7252928c94249f24e926c93248d24b1ec490a279240899492a24f24391ec4a224e3d91ec4926491247923491648924391ec90e47a3d91ec490a48324091fc8fa47b128893c4a224f23c002c8ee47523991c48de46d23591a48ce46523191848bc9bd22e916a4a645922b89848aa4532289138120731226912c6e644910b61d488d87510b1be488a4425368d230ce34722090fc878fdf19d8ce1694732c3a90ec87243721a90cb0ea358c3a8d630ea43121790b48564292133f7c69a34a5a590930ce4223c0
 | 5 => 0x9ebcfaa07ac339f4936a7ab3d49f42e7e756ae09d8a9ae144c339f3bf6a7cd3e59dac41276ac209dd4f9207ac3376ace2a7a33e39d5ab827533e29d5ab4e7c2ae09f010c614ec3a82130ea086c3a821b0ea7be2ea9ef0baa7bafdb9d04f727b6431264898e144c339ed3f6a7b33d89ebcf5a7ab3d49df4f4e07ac3376acf4a7a33d09e04f3e756ba39d4cf3a058c339e68baa774ca79d8ae7e798a009d42e9e058c331bb0c4276f3cb9d9cf2a762b9f9d8a97e792a6b9e4031e084c3a821b0ea78ec3a9e3b0ea78c2529e2894a78939f264cf0e5585229e1031e07ac339e0ce2a7813bf9df4ef67793bb9dd4ee6058c331bb4ee276f3b69daced27673b29d8a97e06ec33740cec275f3ae9d6ceb27573aa9d427ce06ec33129894a752ac79d427ce74e9e69d327aa1e93a5854ce921202e79020b9e1e22e78480b9e30539e25ace786f53a49d1ce8a742fdb9d04e7e1181cb24ece7a2d6cb5953a4a653c77794a9ca23221cb9cece727371999cd4e667313979ca4e5a30c1cb9cabf6a54f16a9ca4e4e2ef3929c8431e1181cb9c8ce2a53c7779c84e3e71d38d8b94cd81480051900ce035a33421914d89a4431127831c3123159c64e2e7153899c44e1c6e93869c2894a709383002ce0a7033809bfcdf66fd37d9be4dee6f53799bc3f3956d3779bb32766eb3749b9cdca63d3719b808b060b36f9b73f9c8ef36d9b609909c05229b593890d66b19b54da66d13671994d9a6cb3649b1cd8814800525a896c9a44319b0cd826bf35e1288b226ba2ea43acd726b735a9accd626af35619d896d72b3559aa4d4e595352173c1f85cf0ec173c1f85cf3519a04d4268134f993cd3a5940c79a6cd304a134b0e5cd2a6933489a3cd1a68b1339a24d0e6853410e5ccd268133f99f4cf667933b4534cc10f533a0e5cce525533899bc320f9f0c899b4cba0cd3350e5ccd04993339994cc514d330997ccb8e5132d002ccb265732a994cca066d11d9938cd664d3259924c8e64532199021ea63f31e98ecc725a331b98d05806033191d9870e5b01ae0c80ec83843b10decc6262e1ac185822262cb8d0dc4c5571630098a3244148005795893262731226910c49a44f30d6bf5e6227cb9880c444988602368cbe61eb959870d1261b30c0028c5837027598591784520c5
 | _ => 0
private def planRawTopG25X37 (i : Nat) : Nat := if i < 6 then planRawTopG25 i else planRawTopG31 (i-6)
private def planRawTopG37 (i : Nat) : Nat := match i with
 | 0 => 0x70898b45c462d17118b45c462d4c3a61000e00109a8008002cd0001002c00c98400380040622e700725e9cc200f0a280bd2b8146018072c00b449173abc81380eb0e683ac39a0eb0e683ac39a16d0010005984002005801827e00700085b4004001736003c28a02f4ae05180601cb00280c45ce00e4bd25b45cf44008d512039a1c90e683b439a0ed0e6d11c00400b003261000e0010b68008002cc2001002d302146018072c00a03117380392f4e61007851405e074a2339d18f54453168b8a0102e28c70b8a010987006001c00216d0010006888002005801827e007000a6987c03d573e39ec01e145017a57028c0300e580140622e700725e828e03117380392f4147a218b9d79c03f4a30735ffe1cd7ff8735ffe1cd6658008002cd0001002c00c984003800426a002000d1087be8177f9a69028c0300e580140622e700725e9cc200f0a280bd2b8010007851405e95ca208b9e880020a1f87341da1cd07687341da1cda1f000801600609f801c00216d0010005984002005c0393443d91ec0e040622e700725e9cc200f0a280bd2b8146018072c00a2e70a300c0396005a1eb97dcbc0ef02839768793b4a1dce7a39f43aa1cc6ba3c116ca19c412870338a1bb2d639b436a1ac6663ab16a9749dde38d4348e2509a3823d68e58f5a3843d68e08f5a3c14078eaa4a63843d6a180f5a3823d6a180f5a8671049749dde3823d6a180f5a85e3d6a178f5a864ae0a189ca28603d6a178f59ff43d67fd0f5a85c3159390cd237342aa16c66237e4f29f010c6858315a158c5674342a9e2466255a4f2a1490c622b4289cad0a284f426a12d09284741ea0e508a843194a10465283f41ea0ea4a6839399a0cd04e83647095411c2835399a0cd06282e777a094cfa82c2eaa0a8baa829413a095045151410a079ca221f40e886d03214ec3a911b0ea216c3a853b0ea21540876ad02281b40ca05d02a7473a29d0cdfe144c33a04d0227753b49e0501e76b1049d5ab8234cc33a0350167b31aea02500e8054019ff500233ac339ffce7278116c9ff4ff67dd3ed9fdcff2144c339f3cde276b1049fdcfea7f33f89eacfde7ecc208df94da216c3a82130ea14ec3a82130ea7ea4da9fa136a7e73a29f914da742fdb9d04e7e33ac339f8ce727e13ef9f74fb67d93eb
 | 1 => 0x2c708f147aa32a3c51f28f00a7a2e8bde8f611a66736215dea3ba3d51e68f00a76b751de8ec3e040e0e7e8ea1cda28a06103281840ca0628e80020058e6870037c6198df587439671c0e5c6ff4731f0bb656b11872fe8b88bfa2e22fe8b88bfa987682801c0021420010005a080020058019a0a007000c02c5ceb0f11fa51839a9460e6a51839a9460e6b32c0040016650008016006015801c002ccb00100068e42e774003128e21cd1a387344d41cd13507368e00020058019a0a007000b32c004001665000801667607b51bd72344e2fa0b88be82e22fa0b88be89870a0001c002db600100068d2002005801828000700080c45ce00e4bd398401e145017a57028c0300e580168862e7a3700fdffe1cd7ff8735ffe1cd7ff8734052002000b40000400b0030aa800e0010148008002e6c007851405e95c0a300c03960050188b9c01c97a4c28b9de06081a2587344d41cd0e487343921cda3680080160060a0001c0020290010005a00002005a60428c0300e580140622e700725e9cc200f0a280bc146db375251b28d65f417118b45c45fd17118b530e02b0038004052002000b4f400400b0030aa800e0014d30f807aae7c73d803c28a02f4ae05180601cb00280c45ce00e4bd051c0622e700725e828f00b173d1a847e9450e6a51839a9460e6a51839a14200100068d20020058018280007000b6d8004001a210f7d02eff34d205180601cb00280c45ce00e4bd398401e145017a57002000f0a280bd2b946808d519d0e546663cd19464346417b9b4420d463058b3c595b4626ca27f0a2c9fa2829bb98f34610aad1802ab45863d33aca0b45f21b1b418f0cec04e16384789da5d9d17830145e63bd1745ef45c08518a138c9bc00cd1598e9456080d16c82f45a783d165af54584dd515c301456080d1543b34541f020728a74520e6d14503081940c2065031450001002c7343801be30cc6fac3a1cb38e072e37fa2783d9d5cb4ca2717d05c45f417117d05c45f44c380ac00e0016658008002cca001002c00c02b00380068862e70cb00fdffe1cd7ff8735ffe1cd7ff8734010002000b31800400b003003000e001004000800344d173d13010344b0e689a839a1c90e6872439b43e001002c00c02b0038004010002000b31800400b2edb6ce8949d9
 | 2 => 0x23d83d97f0a52a2717d05c45f417117d05c45f44c3880000e0015050008002d0a001002c00c20000380040622e700725e9cc200f0a280bd2b8146018072c00b00b173b7fc10a9460e6a51439a9460e6a51839aa0a001000695a0020058018400007000a828004001736003c28a02f4ae05180601cb00280c45ce00e4bd52b01894ab5cc31cd24aaa442f52a8bb948728c52a4538a4e657d2a1c9eadb5cdab6124a675520d29c1c94a60722ab61d4887520d2110e44594e1d294480d3b6005292946f3a5c45288a30948a50d280102d08a4faab555949ea4ed26693949b6992cf4048d085bdaab6935499a4c5224a1149759ed2587c081c1e1525439b45140c206503081940c525000400b1cd0e006f8c331beb0e872ce381cb8dfe9261d34b3afae3cd18e17146385c518e171463930ed360038005a7c002000b4d000400b00334d800e0018110b9d79a0c74a2873528e1cd4a2873528a1cd0a10008002d34001002c00cd050038004284002000d2485ceea916ed24439a3470e68d1c39a3470e6d24000400b003341400e0010a10008002d04001002d15c3e1a46523e30e5fd17117f45c45fd17117f530eb6d00380056dc002000b6ec00400b0032db400e0010188b9c01c97a730803c28a02f4ae05180601cb002c02c5ceb3d042a51839a9450e6a51839a9460e6a9bc0040016dd8008016006536801c002a6f0010005cd800f0a280bd2b8146018072c00a03117380392f4a0d173d23847f4710e689a839a26a0e689a839b48d001002c00ca6d00380054de002000b4b000400b4c085180601cb00280c45ce00e4bd398401e145017938c7c348ca45c61e31c2e22fe8b88bfa2e22fea61da6c007000adb80040016dd80080160065b6801c0029a61f00f55cf8e7b007851405e95c0a300c03960050188b9c01c97a0a380c45ce00e4bd051e0162e755808fd28a1cd4a3073528c1cd4a30734284002000b4b000400b00329b400e00150500080034421efa05dfe69a40a300c03960050188b9c01c97a730803c28a02f4ae004001e145017a572914081a44a496910872a43926e90c32137792104880e44e9b2ba90ae4d4439aa54cc516a4221ca9060b1a4102c55df46c4fe14593f450537731e690203f361082975cc95a400d6e8ff47e4a40c868fa09c
 | 3 => 0xa300c03960050188b9c01c97a730803c28a02f0be8a9d16cac297422b50f4728a69a53d0ea6b15b00dea9b2e0aa6cd3625f07c6a6ba2b50f485ea6b0dca9954d5a65535116c85ea69a2a50ea518a69031e9a34d0a67d33a99b4c8a661ac5148d4da658c4948ee2ca652f7a9934c81b2d31c30e35e1e5821698cd5460934e06cb4c570e99d698835ea618f7c7b23c61ee17f5ffc3d71eb0f5c7ac3d77f98c6000e0011beb0e872ce381cb8dfd33c3801be30ce1202e7a613f5d2921cd4a487352921cd4a48735c3c002000bc5c00400b003530000e00170f00080034c1173bb489e74b10e6c61039b08d0e6c23439b4b0001002c00d4c00038005a7c002000b4d000400ba5f874d2cebeb8f346385c518e17146385c518e4c3b4d800e00169f0008002d34001002c00cd3600380060422e7a5f0d0d28e1cd4a3873528e1cd4a38736318002000d2f400400b00352f000e0018c60008002e6c007851405e95c0a300c03960050188b9c01c97a53d8b9dc6219da48873611a1cd1a3873468e1cd73f0008016006a5e001c00221c0010005a7a002005a60428c0300e580140622e700725e9cc200f0a280bc9c63e17afaafe30e5fd17117f45c45fd17117f530e3180038004438002000b4f400400b0030c6000e0010188b9c01c97a730803c28a02f4ae05180601cb002c51c10a6a93941458d6292542f21c8a3087233a882818e2f4063d2ec18e6793e3126d0bc49b358901010b4ba0428aec10a49b42f0c84a3032133ad2e448033c163d2e04814b5a5bd2d5a345dc28c34300482f41200aec0482efa5b0bbdbfe48428434301062f40428aec1074b5a5a0bbc4102efa59a6887ac3b72d2a51839a3d41eb0f507ac3d41eb282800400166a8e5c6fe99e1c00df186637d61d0e5a9642e77690d0e9621cd846873611a1cd84687369600020058019a6c007000b4f800400169a00080168ae1f0bb656b11872fe8b88bfa2e22fe8b88bfa987682801c0021420010005a080020058019a0a007000c0885cebcd063a51439a9470e6a51439a9450e6850800400169a0008016006682801c00214200100069242e7a578b769221cd1a3873468e1cd1a3873695c002005801a294007000c518004001a5680080169810a300c03960050188b9c01c97a730803c28a02f
 | 4 => 0x10005a6800200580194da007000a9bc004001a268b9ea5019ca9387344d41cd0e487343921cd73f0008016006536801c0021f90010005e28002005976db66b67644b844be82e23168b88c5a2e2316a61c40000700087e400400178a0008016006006001c0035260102bf88b251643fa708a10aff21ea5f882b525010545004050843fa700a1152421ed48c82a40420888208222bba9152d2a42208a900c8529151f01151b804551e0fad46a8dc0a767010f487aafa4d62bc935951d5de8406a3951957910e087097c325853cc962bba8dd46806f51963554618d300b173d45c10a9470e6a51439a9460e6a51839ad3e001000695a0020058018400007000a828004001a268b9de064b180d073468e1cd0e487343921cda8b0008016006682801c0020290010005a0000200596e288ce7463d5454c5a2e28040b88be82e2804261d30800700085b4004001665000801600609f801c003449173d4500409460e6bffc39a0eb0e683ac39aa0a0010005a00002005801827e00700085b4004001a89917e9fcc2ba892eb2a227c6561229ea2286aa880992a1f1a8a875435caebac3bb3069640b99a86070ea161c3a7b5429858b9b3b6ae6570cb98a7c8b1e9f1509a7b54229e3507a835416a09503a8113cea03500a7fd3ea9fc86aa7ed3f29f74faa7c86769f14f7a7b53d69e8616a79d3ca9e34f0a778f810394ee83d87368a281840ca061032818a76800801639a1c00df186637d61d0e59c703971bfd3b03aa991a75d3aa3e62e28f98b8a9d22e28f9a61e980007000b878004001a738008016006a60001c0030f1173d3a269a94c0e6a53039a94c0e6a53039b1f000100069ce002005801a9cc007000c7c0004001a728b9e9c8fd7a7187363081cd8c207363081cda710008016006a60001c002e1e0010005e2e002005d2fc3a74e1a70537e31c2e28c70b8a3e62e28c7261e3ca007000c790004001a6e80080160068f2801c00203117380392f4e61007851405e95c0a300c03960058480b9e9bcfd74a487352921cd4a487352921cd8ff00080034dd001002c00d1ee00380063fc002000b9b001e145017a57028c0300e580140622e700725ea9b82e7a6d8d0e9621cd846873611a1cd84687369b4002005801a3ca007000c790004001a220008016981
 | 5 => 0x4a7a260a309c028455d88b220a1890b506242f46a9b552aea2d46a8926d0feb3f0122c3c04957414d275561e0d96771420a10b09011065804557359f868aae4af30cb10f487b57101055c00402f46e8a754078af366455bd36cabf19a290596a6a94562eb114eb9b3942904d62c1019a2f786685184562b0914e8ad39422a4d6231c189b4e0626187ab755b6ad556c9c334e2ac156b279d59c9e67c6435559ead5569ab4559eacd565063b03018e85e358d37aac8c0c9c33032ac6c10042af7810a51833ad58aa18bdeab0af7aac1022173af786689450e6a52439a9470e6a51439a21c0010006ab600200580182fc0070008870004001a728b9eabf55ea7187363081cd87707363081cdaae8008016006a60001c00355c0010006ab6002005d2fc3a755aaacc79a31c2e28f98b8a31c2e28c7261c2fc007000c7f800400169a00080160060bf001c003022173af7818e9450e6a51c39a9450e6a51439a21c001000688800200580186300070008508004001aac3d4aaaf33c42f24998e692128c21e90ec875aa33d49b72f523d2a4994cc92124da1ea908875aab0706aaa1c1aaad552aa672133cd548ceb551aa813299224caaa7d539b733166e7d535b9b54caa586b19241acaa5552510e875aa4551d91ec90aa305e5922179aa2d510b9261c3c2d50d923542aa08b9e9b72ca8c9073611a1cd8c2073611a1cdaa000080160068f2801c0031fe001000688800200599d81ed46fa9fc37e31c2e22fa0b88bfa2e22fa261e3ca007000b6d80040016dd80080160060a0001c003022173d4f85ba9470e6a51439a9450e6a51439b18c0010005b760020058019a0a007000adb8004001a390b9dbb808584487344d41cd13507344d41cda5700080160060a0001c002db600100059940020059b301c8da258b926d0bd53c2ee54ed0e448224254cd628c44a9ea1f148353c43954ed96648263cbdac4803656080d96a6353aa9cd4e0a30fe615354dc102b3155654daa6ad8ca4e54d0908fe003dd4cc162d83644d4caa62b31a4e3672a601fa1412cb4234d9c63ed4bea5cb26a96d4b020d52b14154a87c2f5fa94c61e3e62e28c70b88bfa2e22fea61e980007000c63000400169e800801600618c001c00300b173aac04ba9450e6a51c39a9460e6a51839ab6e
 | _ => 0
private def planRawTopG43 (i : Nat) : Nat := match i with
 | 0 => 0x1beb0e872ce381cb8dfd33c3801be30cc0622e700725e9cc200f0a280bd2b8146018072c00a9a61f00f55cf95cc4d30f807aae7cae626887ace422d2b9b839a3d41eb0f507ac3d41eb04d400400166a8e5c6fe99e1c00df186637d61d0e5ab9600f0a280bd2b8146018072c00a03117380392f4ffb1efa05dfe69a41f00f7d02eff34d241d87c081c4d0572839b45140c206503081940c514000400b1cd0e006f8c331beb0e872ce381cb8dfdfe4146018072c00a03117380392f4e61007851405f5c94d10f647b03814d1a6887b23d81c0a68d3443d91ec0e06b915c70ce571833885e65aa2a0c2d58433ad5d88b35c50b4d69c2d25184565610bb957622cd48c82ad5419a34e062635eab75712b875c2ae0d702b7edaa06251a81035be0d656f59275bcaddd6eab722cd041d67c0414c5adc56deb6d5b563fd6d2b67570010053cc975b2a8dd6c69075b063a56bd8d35ae0b4d6b5fcd5ac1eb56ac7ad5aa1eb56a47ad5a80b4d69c2d25184565610bb957622cd48c82b5a661d34e062759e2d2d694b4b5a42d2d678b4b5a361d51a81035a22d2b124b4b5a12d2b124b4b5a061d567c04159e2d2d674b4ac402d2b100b4b59c61d053cc9759b2d2b0dcb4b59a2d2d668b4abeb9472e6e54c72165ab0ad252bac3bbae6ce50c0094738b251c85e65ad09d252ac23bba2b4e5033a19a355066833caccd66173f4d050035513d559729b53a0a6c92d453d3a173f596acad3a2b29509218d3088627c639453a2b274c2500530ab24c00063b8b018e85e358d30ab22e2cac838b13d4bf10ced63d0d49263e7af84c2cb9b3942904d6358e0ced63433a7c63e7a2a0c2c8ad39422a4d62e2212853404a0978ac61db514d58b65ab53e67958a06236a8188978114a7bd6709e66ac2790d84c00063b8b018f58919a2178d629e655d8cf2b10b7b042af3410b5817a91460cea2f4ac3a79149cb5f042af50d627214532904c2ca7633aa70cbb9586042d61410a85e45322a4c2d58433aa260bb833a114b55045233cac1d342b0467943d133524ab7b0622f341895812592792b005182ee0c86afec590418b3410633cabf2792afb57c1232754b18b3f040ac3c103574a4f8366af65082422756af5579041aca8cea6a94a7a70ca309c2284281c8b3578041d5dc106518
 | 1 => 0x1ee09adffc3d71eb0f5c7ac3d77f9c52800e0011beb0e872ce381cb8dfd33c3801be30cc0622e700725e9cc200f0a280bd2b8146018072c00a9a21eb3910b4a1c70e68f507ac3d41eb0f507acccb00100059aa3971bfa67870037c6198df5874396ae5803c28a02f4ae05180601cb00280c45ce00e4bd573c7c081caf757b439b45140c206503081940c57b000400b1cd0e006f8c331beb0e872ce381cb8dfdfe4146018072c00a03117380392f4e61007851405f5c91ef8f65c723dc7393ff87ae3d61eb8f587aeff3155001c00237d61d0e59c703971bfa67870037c61980c45ce00e4bd398401e145017a57028c0300e5801534c3e01eab9f2b989a61f00f55cf95cc4d10f59c885a50e387347a83d61ea0f587a83d66db0008002cd51cb8dfd33c3801be30cc6fac3a1cb572c01e145017a57028c0300e580140622e700725e9ff63df40bbfcd3483e01efa05dfe69a4af5a2b2bd4313af48f5abd03d6af38f5abce3d6af3067c3c019faf293cebc80c7af182143da313af130eabc2276af01696bbe5a5aed9696bbe5a5aef30eabba252aee1696bac5a5aeb1696bb65a5aecb0eabb014daed1696baa5a5aea9696bac5a5aecb0eabb019faeb9696bac5a5aea9696baa5a5aea0b9dd000caae98735ab81cd6918735ab81cda38000801600618c001c002ccb00100053060020058ae5d0d44a7ac57483942e27390b89ce42e20e5261c40000700084d40040016680008016006045801c002e70173b9bc03ce6e0e6b9b439ae6d0e6b9b839a0080010005984002005801827e00700081c80040010b60b9e88016bae887359ee1cd7338735cce1cda3800080160064c2001c00216d0010005984002005c0387be3d9ae80f70394ffe1eb8f587ae3d61ebbfcc4000070008df587439671c0e5c6fe99e1c00df186603117380392f4e61007851405e95c0a300c03960054d10f59c845a573707347a83d61ea0f587a83d60040008002cd51cb8dfd33c3801be30cc6fac3a1cb572c01e145017a57028c0300e580140622e700725eab9e3e040e2a56b9c1cda28a06103281840ca062b9a0020058e6870037c6198df587439671c0e5c6feff20a300c03960050188b9c01c97a730803c28a02fae48f7c7b27da1ee39c5ffc3d71eb0f5c7ac3d77f984fc00e001
 | 2 => 0xaf08ce2c125a5aef9696bb65a5aed9696beec3aaf0896ec105a5aed9696bbe5a5aed9696c0e2e77690cc9ec01cd76e0735db81cd7580736960002005801a3dc007000b4d40040015060008016edb76d5232c0cf2c3898b884d62e23898b884d6987a5e001c002b6e00100054180020058018422007000ba085cf6051290b8c39a2680e6871c39a1c70e6b4f80040016dd8008016006536801c002a6f001000462e2e7a4708d9cfe1cd6918735ab81cd691873692000200580194da0070008c08004001696000801700e1ef8f66c083dc389bff87ae3d61eb8f587aeff3a5e001c00237d61d0e59c703971bfa67870037c61980c45ce00e4bd398401e145017a57028c0300e580153443d6b0196945c61cd1ea0f587a83d61ea0f59a7c002000b35472e37f4cf0e006f8c331beb0e872d5cb007851405e95c0a300c03960050188b9c01c97aae78f810395eeaf687368a281840ca061032818af6000801639a1c00df186637d61d0e59c703971bfbfc828c0300e580140622e700725e9cc200f0a280beb923df1ecd7bc7b826b7ff0f5c7ac3d71eb0f5dfe6b6d00380046fac3a1cb38e072e37f4cf0e006f8c330188b9c01c97a730803c28a02f4ae05180601cb002a6987c03d573e573134c3e01eab9f2b989a21eb3910b4a1c70e68f507ac3d41eb0f507aca6f00100059aa3971bfa67870037c6198df5874396ae5803c28a02f4ae05180601cb00280c45ce00e4bd3fec7be8177f9a6907c03df40bbfcd34960265ad8046696001eb57fc7ad5e81eb57a07ad5fe18abaf062b5fd29b4d388635e4063d7f06695fb61d57e89b55f92d2d7e0b4b5df2d2d7e0b4b5f761d57845d55f62d2d76cb4b5db2d2d77cb4b5de61d57744a55dc2d2d758b4b5d62d2d76cb4b5de61d577462b5f52d2d76cb4b5d62d2d758b4b5f4173baa44ed5f30e6bac039ad5c0e6bac039b490001002c00d1e50038004604002000a83000400b1083abe8df5f2af889ac5c41ca17107285c426b4c3c52800e0016db0008002960001002c00c2110038005cf42e702302f038e1cd7370735cdc1cd0e38735996002000b40000400b0030aa800e0010af800800208a173bc0c33f5f00e6b48c39acf70e6b3dc39b490001002c00c1400038004052002000b40000400b8070f7c7b35ef
 | 3 => 0x580190fc0070008aa40040017550b9dc62338b150735d601cd6ae0735ab81cd7680008016006a5e001c00221c0010005a7a002005bb6ddb4f5f27b3cb0e262e21358b88e262e2135a61c2fc0070008870004001506000801600618c001c0029a21eb58a4b4aed40e68f507ac3d41eb0f507ad1fe00100059aa3971bfa67870037c6198df5874396ae5803c28a02f4ae05180601cb00280c45ce00e4bd573c7c081cb14589c39b45140c206503081940c589800400b1cd0e006f8c331beb0e872ce381cb8dfdfe4146018072c00a03117380392f4e61007851405f5c91ef8f66c083dc389bff87ae3d61eb8f587aeff30bf001c00237d61d0e59c703971bfa67870037c61980c45ce00e4bd398401e145017a57028c0300e58016c4a7779f010c6c483d6b118f5ac443d6b110f5ac422ea9478baa81b37f9d0557899245f9ed90c6c40c3a455cde2c365a5b0f9696c365a5b0f9696c3cc3a9c89f0ec365a5b0d1696c345a5b0d9696c38c3ab0e9172c345a5b0c9696c325a5b0d1696c38c3a21a8baac365a5b0d1696c325a5b0c9695dac2e727a4e285c61cd76a07345c61cd76a0734456002000a9e800400b0030c1000e00169a8008002eaa173d2bc5d4f600e6b57039ad5c0e6bac039b4da001002c00d14a003800628c002000a83000400b1083abd7f020faf889ac5c41ca17107285c426b4c38c6000e0015050008002d0a001002c00c2110038005d042e7b0c09485c61cd134073438e1cd0e38734456002000d2b400400b003080000e00150500080036171f02072c2d6150e6d14503081940c20650314ed001002c7343801be30cc6fac3a1cb38e072e37f7f905180601cb00280c45ce00e4bd398401e145017d7247be3d9af78f704d6ffe1eb8f587ae3d61ebbfcc6300070008df587439671c0e5c6fe99e1c00df186603117380392f4e61007851405e95c0a300c03960054d10f5ac065a517187347a83d61ea0f587a83d61158008002cd51cb8dfd33c3801be30cc6fac3a1cb572c01e145017a57028c0300e580140622e700725eac292a69a9ca3a6a43d6b098f5abfe3d6aff8f5ac243387778ce269f37eb08ce7e69928e12e8b22c20c3ab07d83ac1a5a5b061696c185a5afc1696c16c3aafd4e2ac145a5aef9696bf05a5aef9696beec3a
 | 4 => 0xb0f9696c365a5b0d1696c345a57bc0b9ca6937876a0735ec61cd76a0735ec61cd4808008003678001002c00c22e00380050b6002000bb4c5ceed22383cc039aeb00e6bac039aedc0e6d57400400b00334d800e00169f0008002a7a001002ddb6eda76cbedacee71317109ac5c426b1711c4d30e17e0038004284002000b41000400b0030c1000e0017558b9e79a2ea76a07345c61cd13407344d01cd4808008002d34001002c00cd050038004284002000d9daceb674b35d9cc7ad6711eb59c87ad6711eb59c2cc966fb3259bacdb66cb3593ca74566a7edd9a5875668b33d998b4b6652d2d994b4b65f2d2d97987560fb32598cb4b5f82d2d830b4b5f82d2d9898756619ce5980b4b65f2d2d830b4b60c2d2d97987560f7ed5974b4b60c2d2d7e0b4b5f82d2d9705cf65bb2d596439b6580e6d96039af2f0e6d95c00400b003224400e00145c8008002e16001002d1f0f1aa70d959e5cf791711c4c5c43481711c4d30f65300380063c8002000d37400400b003479400e0017bc0b9ecaafc77b18735ec61cd76a0735da81cdaae0008002e16001002c00d1ee00380063fc002000bb4c5cf4db76ebb4439aedc0e6bac039aeb00e6d57400400b00321f800e0018f20008003444001002e01c3df1ecd9507b8f797ff0f5c7ac3d71eb0f5dfe765300380046fac3a1cb38e072e37f4cf0e006f8c330188b9c01c97a730803c28a02f4ae05180601cb002a6887ad6522d2bd8c39a3d41eb0f507ac3d41eb557000400166a8e5c6fe99e1c00df186637d61d0e5ab9600f0a280bd2b8146018072c00a03117380392f55cf1f02072c516270e6d14503081940c2065031651001002c7343801be30cc6fac3a1cb38e072e37f7f905180601cb00280c45ce00e4bd398401e145017d942c9f64eb20d936c9964bb255926c91649b24591ec8d645b224b3623964329ad90ac8364028258fec7d63db1e58eec507efb1d1fbec747efb1458e6c71637b1b58d6c507efb0b1fbec507efb0b58cac62c55b1a58cec507efb0b1fbebdc7efaf758cac62c55b1858bec2c7efaf71fbec2c7efaf758b9ef962db163de86902e27bc8b89ef22e21a4261c45c007000a16c00400170b000801600643f001c002ed6173d8ac9b4ed40e68b8c39aed40e68b8c39b1fe001000697a002
 | 5 => 0xb538b9edb74287b18736db41cdb530735ec61cdb6280080036d1001002c00d6c80038006d8a002000db645cf6d8b6bdb5839b6ac0e6db5439b6ac0e6db5000400b0035b4c00e001b6900080036d1001002eda16cfb675b36d996cb1715b2c5c56881715a2130e8f50038006d94002000db2400400b0035b2000e001b538b9ed8f17db530736d4c1cd7b18735ec61cd45c80080036c6001002c00d6870038006d8a002000db12d876c2b5d5b047ad6721eb5b007ad6721eb5afed676beb59daf6d796bbb5d45968156b99d15ae18756b7b5b5ad4b4b6b42d2dad0b4b6652d2d989875661b59dac8b4b60c2d2d97cb4b60c2d2dac5875668a02dac0b4b6652d2d97cb4b65f2d2d9898756619ce5980b4b65f2d2d830b4b60c2d2dabc5cf6aeb33dab439b6ac0e6dab039b6580e6daac00400b00323d400e001b550008003685001002defaf7c4c8daa5ef56881710d205c4f791710d2130f6a80038005c3c002000d39c00400b003530000e001b538b9e7ff17db530736d4c1cd7b18735ec61cdb430008003685001002c00d4e600380063e0002000da945cf4e47ed5a9039af2f0e6bb7039aedc0e6d95c00400b0035a1000e00170f0008002f17001002ed476a2b50da5ed4169fb4f5932c9764ab25d92ad3b69cb4dda6ad33236b4c4836c8769798914d6d2d6958f15a52d2763a3f7da48fdf6923f7d8ead2363eb1eda42c7763a3f7d8a0fdf63a3f7d8a2c73638b1bda3ed1d63a3f7d8a0fdf6163f7d85ac73638b1bd8dac6b6283f7d858fdf6283f7d85ad1b68cb45da2ad12f791715a205c56881713de530f6870038006d0c002000da1400400b0035a1000e0017bc0b9e7cf1947b18735da81cd7b18735da81cdaae0008002f17001002c00d6840038005a6a002000bb4c5ceed29cf5a0c39aedc0e6bac039aeb00e6da0800400b003530000e00169f0008002d34001002d1f0f1a4b3bf3de5c3481711c4c5c43481711c4d30e22e0038005a7c002000a9e800400b00334d800e001b40c5aa37e4f2b400f5ac483d6b118f5ac463d69fa91c27e8470b3fd9fa7431669d0557a7e44f2b3eb0eacf967bb0f9696cf45a5b0f9696cf45a5b1030ea72a7ccb0f9696c365a5b0d9696c3e5a5b0f30ea7227c3b0d9696c345a5b0d1696c365a5b0f30eacf2470
 | 6 => 0xbd3867ef4d40cbd2ce92f484f3bd1831ef44085bd0d0223912a6bd050da2653998954e4a247336bcfce7af3d426bceb2d62613928621f3e0c6ad7bce09daf37392bcd1f3e192616831a29996894fbcc894a3d87cfbcc2299968c8783419d562e6a9bcb8536268ad7873253d62ec76659b1d602e459bcb4e7af2b28ebca50aa238fdb88cbf0a1fa2c8bc98ce2f25599bc8de42f1eb9fbc72802f1a9eabc650a233140c8b74e96f1778abc4de22f0f786bc2bf68a58536bc250a284e7cfbc1de0af03780bbfbb744c8431bbf5df6ef977b561229aef5779bbc096c3860c7bbbdddaeeb774bb9ddc915a94fbb88ce2ee140cbb78cd0a6afc22820940a062a7bb75022edb426aaf4e92ed940cbb5ddaaed3768bb38c56ecd39ebb2d5baec956abb1ce1aec5560bb0bb76ec140826f93ceebe8a6baf5d76eb975b27c8932eb575927d831eeb17573b921eaead75527b08daea895514e0216ea7752ba8dd4123c87fba7832ad2efc2ba709421700c428188a5f5e312ba6bb76e9974bba5502281a250ba4cc4ae90e0dba38932e8d39e60d5d14a34229ba25902e86dadba10222e8224cba006e2e7ec93b9f5cf6e782fab0306e2e767cbb9d10a45380854929771b79739af90896e71737b9b5cd41c8083b9a5ccd0e450897e8536c82250b9908a5f5e4a8828820d6280417ee0931857731b985cbee5d72d1bd08a6e583b2b9586e2e54f555ccdca6e517270d786b2e4c3b17661282e4b2c8b9249b57317230720204234922b91009ae43720b8fdc7ae3b71cb8db1fee357191111116e30327b8b8eb6e2d71505884698f243db8a009a23c2a7b898c49628c7178905eae240207e188d9759711b885c3ee1d70db865c2c6e4312b850896e124a75cc5c22e0f70625cdc142f641105b9a86e09703b815c0524b70017692201620220ae0542dfe2d3b7f5bf59896fc4395bec2aa9ac7898052df56f9b7c5bdedec2eeb7aba2ade8c69b79dbca37b6ecb778f5ade23d6b780f5adde3d6b775b9ad8f6e6b76dbb2dd76eab74dba281721ab6f30eadcf6e6b3d1696dbe5a5b6e1696cf45a5b72b0eadc96e3b711696dbe5a5b711696dbe5a5b70b0eadc122bb6f9696dbe5a5b6e1696db85a5b6f30eadbb217b6e1696db85a5b3d1696cf45a5
 | _ => 0
private def planRawTopG37X50 (i : Nat) : Nat := if i < 6 then planRawTopG37 i else planRawTopG43 (i-6)
private def planRawTopG25X50 (i : Nat) : Nat := if i < 12 then planRawTopG25X37 i else planRawTopG37X50 (i-12)
private def planRawTopG0X50 (i : Nat) : Nat := if i < 25 then planRawTopG0X25 i else planRawTopG25X50 (i-25)
def planRawTop (i : Nat) : Nat := orbitField (planRawTopG0X50 (i / 512)) (13 * (i % 512)) 13
private def planRawD0G0 (i : Nat) : Nat := match i with
 | 0 => 0x81021c1c74e9b224488e040818e18c558c18311041e9011c040812a0454102048c6954670e1c06501830690204087018f085418f060c19d08102152c58b141e3c782040c702040c10218101021a0c18e363468e467461428915a44834e2a1a8d8aa54c469c548d1aa1a711aa468c7144850d943838dab48915a3366d18e2890e1428707143a90e9d286ca14183061b283468c283470e0090e8004180020c08e0204091862a1831c0c001870000208000c3800010403240c1833a10204241c7870e58388103c40000000010a000010a000850408182043020204341831c183070c303080c343071c1c102060810c080810d060c70218183070c303080c343071c1c606467461122ad22448351aa54c588d388d1aa5434e2a468d18e349122b5668d2346388a422448a43a7521a2244e0e2290e9d3a68891222448a182448b1a2448e142862a483060c3431524343468c188c6111a30e16183c7a43a74e8d388d1aa5434a9c388d18d2a8ce1c383899d3a912132670e0e1e58b1d3a3c7952a3879d2c58e931e3ca8e1e74b162c4c78f1e2448a182448b1a2448e14286233a4c68d1a3870e188ce8c183098d1a3470e1c3060c1870b0c183078d1a3470e1c2460c
 | 1 => 0x384ce9d6490993547070f2c5959d1e3d1951c615a44875098305470f3a58b16262448a182448b1a2448e1428631563060c423460c266068d1e3468e1830912568c712484891248749123838924344891212246121a307ab4890e9d460989c04a8e0254541232aa91a33870d835610dab08911a236ac22b56a953208915a346a8a03481151d36512042850d944811224468d5043a74e1c4870e1c46711910690231629122b08a92043444e9c48711a31e0ce8454a8e9d48111a32c587a32c742133a54e152a54e0f4874e962c6cd9b446d2142850e943a44d1d1e4c78f1e5879b284478f02055810290123040812a020448102080811224e2312244833610d81020c081141008116040830204504020458a287450a145058b1608d3256ad582540810270081311a8d8aa54a81a2060c1b2081022a06681a30669584081118e34ad2244888d1a34109ab048c10204c419b060c1ab460c984380c983060d2040810e0e2690d93264d524186cdab64ad58d46c46aa70c58b81a8d88d46a98aa5438dab3688da31c8992b56c952244a871b569122b466cda31c6d21b446cd8222ad2244809182040988204a81025434e2a468d183360c1835610204460c883380c8a4
 | 2 => 0x20415a31c41210204121d3a74d1020406101a307a43a711aa2a7119c54a8aa3465519c2674eab484d5a4484ce9c569189c388c7963a3d19648755152a8ca9538492243469592249091a2474e231e74e93269078f383ce963a58b13264d21d2c48d161e4c7921e3c48a122cdaa12a9c0912244a362244891c6d21b406cd8a40c850a14a858b1628dab1428523162c58a36ac50a148c58b16a8d3972ad58d62e1fb162358b870e188d46a9faa623552a1c9d93956ad3b1468c72764c992b4e9d3a31c6923948acd31348c71a4891224344c9b254e152370a86aa62c58aa1c895a4649111c5474eb2547072256ad5a4448911c1c4ce93264c9a33a3099364ad2241aa98b862c55234639132449d12a1c915a03a88d13268c60c244993248906aa62e152a1ac550d388dc2354351a31c815b2489102a387072056ad5a4408101c1c48eb23a9092a24707123a74e9d244891218e19271a3460c403c7ab46c519c628d52a4634a9c1c6d21d5674d954658b2b3a3c7a32a38da44890e9b366ca8f187060f1a38e165690e9d1a8d523387071b566d01d486521d2c58d921e3c60c186470c549060c186c68e1c70b0c183d21d567469c468dc2a1a54e1c628c6aa4634aa3
 | 3 => 0x1a346291a448b270c5c22548950e32ad019328c71d486c7115688c91223188e20ad22354a9c3162711aa46c551c548cd2448c95ab346959a488d92b5440ea420a91aa62711aa46655a442850ab64acc9932915a43284c9956651aa467119c48a91904874ca132652103240810344081d3a68d1a48ac81d487481a20a921c2068810484048a122d13272c990d54c44b17e2448912a848e44ad1274488527722850a6229132542c58b148990a142950b162d8a181019321ae1fc670fdfb87e355318ce188e5ce603264b9c2a543973972c9cae5ca970e42ad0a14284721570192b42e15213469cb256ac6b170fdfb81aa9c0d46e072964e5cb252b98a91c855a742a918e48914a1346871a5688d2334a920c34695ab56a953154a952b366d5ab34691a33438da4366cd9b5465cb962e06b256c93a7469c7194864c9948e55a432c519918fdcae1a3470c70c860c189c69020c9c3862351b11a718a24ea95a4569101946707105690e9d44648101c4121b207080c623100d18408231a7081d3a912102070e0e207480e2874a14183080c62ad10d1a3872a32c95b870358aa1c855ab64c90a154a87194864ca34638ca44264c991c655a45691099466460c426468d
 | _ => 0
private def planRawD0G4 (i : Nat) : Nat := match i with
 | 0 => 0x46a91984260c2b30254b980e5c8d70e04b88c258bf12a593964c94ae52a452e80e058b16294a9722942872e5cb970e1c2762c538e4ec93a74e9c72864c993250a14281ca192862c54315701cb26435c3f8d19f8d62fdc3162398398101cb06ae180e50e593964b943150390b960a10a11c855a942a90b142c99316239932448952a56c992b56891224481032403902b40810201c8152a4031c3f723060c5c8068d1ca920c3061cb256ac6b170c553154c550e52c9cb964a58a064ad92b4e815201c619294060c0e30911184660638643060c4ea468d1c3188c443460c30615ab56acd9b468c7184860c234638c243060c181c9121b366cd9a488c8aa3a850a156ad92446ad51d48448a43284c91227489a2264891168993964c84b17e2553812244a24e8910a4ee450a14c458b1629132142d8ab18850b81aa98b162c47206481520543902b56ad5a01c855a1548550e42850aa34e55b95635fb11aa592b72ad4a472acd1a628c72964c992b52a54a31cfdc3f62c5c295ca588e42c93a142a8724568871a64a509a1864cab328cca448912193264c99323070e463061122c9232483512b48c922238a8e0e2274eb248448aa3839124448911c1c44e9d3a74891
 | 1 => 0x46495a43a90ea04080c993a49019246491942652193248d123a489190e1c43870c95ab10c5188426559932210a3241c38862c55a4482152a4874e08344922a3a20d1248489050ac95850a19506128d50912242850c242850e80388402040a329050a14642850e28285102c2850a1438a0a1440b0a158b964358bf7ea93a040813a01c9d9316281932548100842e5f860c1d387721c388622040e4285087421d92a10203a10e203070c20d2b0ca83380c186a354191860c8c307401d9070e21507341c407342042a64ac6aa70e11b1628d01932650191c80cab56912234664c8832c9c060c191866218307401d9070e215081038c99321cc87561c3884620407321d5870e211881031c0e1c1830718183081a1830e0e1c3860e184124819186621830d388c31c0c18e065418307321d5870e211881038e9d321c907481c3883820407241d2070e20e0810306060c206860c383870c183081a1830e0e1cc3162fdc3846c552156adca142e55aa72c99317ee152a54e1c313091232629191830c95ab54e18a3468d8b256a142864e592040815b256818aa40a102b64a8c2448850a164ad59830615a840815a03084c203060c2142ad92b3060c245690c2130c55a4
 | 2 => 0x62fd50d54fd8aa64adcb24e8d7271c650191c82038548100e32e55a448c519932c54a972a593252a54a962c54b156a87227ec58b1628d92b44c912972c913256a95aa46c552272ad5bf7089ca244e55aa64c95324891c3136c98a4646cdab568d8aa36894a26489122446d5a436c511b5689132566d52336acdb818314a98f1dfc61afe6c67efc6b19ae1fb81cd60407301ab562d47358f01cb97ed58b252a54a91ca63b272c9fa962a63387119c315ce15395cb952e1d0192b44e152262ac62244c86b170e1fbf1aa988e52c993972a548e44c94a2448872256a512a44a8db2569111b366c71456ace2a546cdab44ad12256c8da4446d1ab36c8d9b56acdb2488d5ab28ace9456a8ea4485159428a8d9b486cda45650ea428512144890d9b446cda436acd944850a1d3a50a1b2850e94366d12281019321ae1f8d7119fb870355465cb972a1cb99385c8a02b56c9c225491cb956e1fb162358aa7ea950e4ec9cab569d8a764c9ca4566d89b1830a145691cab366d8a31c50e9428a9229445121d2850a1b36c911b366c93248a830638c5523548d1860c70306401d0324e8042b54c93aa10c993862c442b54643991064cab40651a346215ab62a95084891523
 | 3 => 0x3a688aa263d19b2844dab728d53854e04a36224da4646cda74088da7649d02b402dca762b938b80e5cb8702dcb216c900b70c85b2562dcbf7ec990b64a512b546d58a16c9c3856ac5ab626d8a416ad13f8cfdc4d8cb974070d5735811e0356ab97395cd572e80e53bf72fe34d5d1e0397ec93b262e572780b972070ad92740c972744e5cb18ce183960a593052e58a980a54b972a603262e5cb17ec513970a54b052e54a252a5138526d93254fd8a244c94b252895a944a992272891326489cab54c991b64c4db1448912944895a26488da244c633f54fdc275c9d532709d3b256b93a772c903864ad3a062fdc394e9d3c072e593164e15a072c9920409d3b970fdc467efd3a75cc98a75d0203972e1c2e5c9d8ab1881027403902740393b962c53a71c810207ee460c183183081020401b19f8d7119fc67e3973972e5cae1cba03980e5c2e70b873072c183060398407301cb860e180d62fdcb14e9d88e52e593272c54a962a4cb256a98b146a952a7ec51b854815aa4ec99394e9d02b48658a340ad5b24080ca448acca4408102b4e65220328192032acca072ad8b85481cb2648102072a8cb248a98b170a9531468ccb256ad8a432c95ab326552472ad938
 | 4 => 0x160408b142d48b162c184520c1831c0408402045830204203020450a168858b163850a148cd223468d0208a818446c993764c990308881840868d03060c72b56ac71c266d5ab601021b084c18e5288d8c44354a952a982a46a51a960a58291c391224438722528870e2244104460c21c56ad82b56ac184360c2042244183063922452912241c1022722081831c89522448910c0410104085020f06381841e081844008da3363911b2830d8d4489123528ce22388948e3688d8e1c3871b366c6143850714446cd9428307121e00208061158748200041000000061c184480c19d101c283088010306381831c1c408106c4060610204086410306381831c0c7071020414101c38e4874d0c3a351ab467121c3490d111c3870e3a74e8e1c2858b222c5891c2850e1428d233468d1a186919a4468d0e227089b224460e1c74b0f185869c4870a9d2a74e9d267498e1c5878f1e3c70e2c74b0e1c3870a162c78b162499c263070e1c4ce13364c98c1c5478f2a3ca0e1c3ce96262870e448972b54b93a944c592764c982b56a58a44ea95a07efd932649d3a0329d024426523870ad0195474c924064912324919c486891d70e14b16290d105488d982074e31628952a
 | _ => 0
private def planRawD0G0X9 (i : Nat) : Nat := if i < 4 then planRawD0G0 i else planRawD0G4 (i-4)
private def planRawD0G9 (i : Nat) : Nat := match i with
 | 0 => 0x52dd4b060c193c64adb9d64f1e3264c95b56aad5ab64e591d48755ab2c5921656ddbab56ad23060912242c74b3248595b22cad59d48ad223366c48b12c18306ac180a162d4a9523870b402c58b1c2859b349d3b21a3468d62f1e3162c5abc6ad5ab546d5aa71c68e9a3474d0e1c38724384d113444c62b1aa9bb738ace2b38718306089830269098e1ca58295238e13263158d54a8e1c64711221c38d1a4068d1a1c4c99b1c4d5a2344c920404890c563468d1aa9ab554a952e6ab972e5c70e9c48b97201c48b1224593b14e490221c390204030a8f363cd8f18906a360c0aa42a90a9536a548f3a3c70f2a3d39b1e3070e2a3c78c48351a33854a952aad19c2a54d9b1c38912243878f28387a4364878f1c3870e3238da33680d9b1838c0f189068d1a34e2a3854e952a8caab56ace9d3a4d0931c3cb0f1e6078e489120e1c387162c5870a162cd8b162870a1485521183870e2670993264c61846607951e3891d243870b242d01a343891c243070e4808eb052a54a23a918295691b83088818456c18306ec1822366c184600c22452a54a448ac184640c21d56c959d3a901843a0c216061121d52754a9449159d3aa51243a740813604094020448308c0081
 | 1 => 0x648d1b76edd5b76ea4d2b343983734c948e4664c8c64351ae5c8d1a34eb93a3488d1a456653a732653a04064e9932a4c91444511118ddbaa54a8e2b38ace1c60c182460c111148447296044e11408888e52c548c1c708a21c3889122388ab44ae2be7ca91a37cdce3964adcab6e84d1a7cf9f437cf9bb76f0254a8101cab6eadbb0606481060f98376eddcc36491824730dcb278c9cc0649159d64c949d3a75c9d48a9122122c4b76edc50b622c58b60c180e1c2d38b142d1215cb9c8d1a346b8870dc3870f21bc78f1e3256ad73c78b972e1cd5e356ad5a8e56c958e1c8cd2918c86a372c4721429d0a142387325284d1a443919a3668d1b18c86a360c11a3468d923648d1ab64ad4b0526d4a9366d59a56653a76ad55a4489ce9932b9c2e1c9d8a7183919a4e68d8c384111c64a93a24438c99323872b4464810363902a403072a449c71c2050810283158d38a549c3870e2b38915a444a51144488a14283872420908101c387103841710283070e56c952a468d5ab5684c8b16853a11c390aa42850a11840811168858e207080c1c3922b48f9bb74670e3760c0e152ac959d3aaceb760c0d1326ddbb778ddbb060c1cc386e5cb964f9f3264c9829524878f
 | 2 => 0x10684070e9d01918346a75c9d52e54a93a3468d1a01c813994e81199401840664c9aa010203ab562041910203874ec470e0e204221020319102039c246491224184060e2042b56b95ab561c4080e20419101c3a4489d20824204071c1c3a0242040836204061c1c3b264ca6458ac552a8af9f2a56ae2be7ca10a18b162ca8b15f3e7ce61c37302047810193264f9bb74060c378adde376ef9f3e649123972e602b48c94a95ca54891225f3e7d0df3e142dc0b16c458b16ddbb778ddb8e142d70b522d8a84e9d42819006b178f18b262c58b24ed5a8e5cd570e1c3873264c872856a142856395211ae1c315501530603872850b942850390b960a10a152850a144850a218e553954a992164859214231c8d54d5aaa56a902e5c393ae4e387204881020483872e5cb8620408872330606321ac58aa46e51a952619294060c0e3061118306070e629d3a74e30722548860e306cc18363068d46c182352a4d985661598309cc1b8af9f3e7cfa1be7cc9e3c73162b07cc15b56a9172e64f9f2b6eddbb76ef1bb7142d88a16a9ab0609c58b14a90a0408508c72355356aa952a5cd572a56a952b54c9cb240b9720408070e1c393ae4e9d0a4426949a526863e7cc5923
 | 3 => 0x54e54a96ea54be7d15f3e7cddbc386dd829448a2c5a3462c572f1cb960c991b36f9f4a94f9f2b5ce55b264dd4ab60891307ca512956ad124488923052d5aa95231f0d1a346c3950e1c386fde3f78fdfb760c58bc7839c356aa54aa54a548e6af1a8e1c39829443148d62dd8aa60a983760a58301a3582a548d1a91c891376ec1caa64c91a3648d5b044a583052c183c78c182260a513044c912b7cfa54a7cf993564e5bb972e5bb77cdd59b48ddbc386ddba44ec993064a4da236dd11b526d83064c983052a55b060dd5225cb912218dc6bc86f1e3c78e1ab86ae1c2a52a872e5c3919b4e9cd9b18c06b15cb98b162d5e3546891a344a53a74450629468d8a33888e1c54718293638a2228394a954c1523528c72b0c192060cd572e5c9d3ab6ab95b248b93a70e2043c102138810d5ab56af1a871021c88109d0200e2042e5cb8388109172e5cd53a45c9d22b48ad9240e204321021939109121d0e2042b10215b2107440848204050a80c8510d4408142d70b161438810b84070e28285102c2850a1c5050ab93a018346ae6ab98b562c552a4ea90a7622043972f1388101d93264387081085088101d19a341840864c9ab264c838810804070ead5ae5668408
 | _ => 0
private def planRawD0G13 (i : Nat) : Nat := match i with
 | 0 => 0x80dd832528923052ad82912d5bb06ec1bae60a45351629f0b149c58a5c2c53716a512914c058a442c529170de3580fdc3872e5cb55cb9932954654a952a03c78e5f3978b9e2e5cf18305cb98306a9dab572e5f3e791e1c7871e3b76ed5ab76ef20408ee204062c5f3e8b01839810e04081022cc8b162c564d60377cf94b760ad4ab80c5cb954a9ba960a54b56aa54a96ea5ca964e5e3980fa04080f95ae72ddbb972ddbc386d5e355ce5c3162c993262a952b56b9e2e78f9f27869d5a74e9d5ab993254a99321ca870e1c372d5aa048922c5870e2c564b97355c9c62e1ae1e3862d588e5c9d00c6a3572e5cc5ab154b95274e3873860b9730603228d1a346bc78f1ab870f9f3e70ddc3870ddab56a387377cdc70e1c9d3ae78f17354e9daae48d5aa778f1e3c86f13b56a9d73578f1f356ad5ab76eb902040f17204e81ab55cd5ab56ae572e649d7355cd5e355cd572b4e922c5870e2c580f203c8101e4378ad82b48a4c993a75f3e78f1f3e72d5cb572e5abc6a7511d48a5227409cca0323170d6ad5aa74e9d52e548d3a35cb90275c38ca062a53a752a463e1ac572e62c18b162c072a44886371aa93a754a972a52a9529608100e1cc18307cf9bb060c202a
 | 1 => 0x5e50da95ea448f2a8d1226e6cdb0366d4a84628d1a622d0a850d9b0b50f45a85ebdb36427150b34d942f42857b6168550b42d859a5e2d0af50a17a13828993462d0a850bd78b34850a8502cd21447061224a869b6034db01a89b8d44c0712387152a244892346a951b348910e348cd1a42a071a5468d21426c79c388d18d28c112952354b01a3d51c468d095468cd8e26a8993348471338711a3264cd1a44a581b44a4694446cda91a6d492246d10e1e8c78f286c70f3854aa3243c79b1c4d19a264cd1b2a7069b5234a221a50d8e248c912387078f285070f3854a9c243c7941c3ca921e3c7850a697850a18a06521830912242850c24787466c4081c183070e185a842d9b361a6d1095ea49224488528163110e122848b5085b366c34db012bc4895ea4489123892a24894231429423342c58b14a118a1428d0b162c6223830622384868d1c3111c183070e1284d2f5ebc69436a5422123caa3468c78a18305a134bd7af1a50d89508879b366c521427050a144c521384c58b1630d9b2a3061b2a38489180409a020578228a4081122542212244831e8c204162909c1428513163861b2a306010a00106123060978f9bb752d654a78f1ab25c9d9355cadcb2
 | 2 => 0x2ea9017445d4a3185cbaa1aa580d52c14b7523903140818291c5d1a362a8b97528872162a10a84238ba3405d4970a1543d4419b970ec5488102db2f891220d52c04bd6e818306029b0b18c048b6cbe24488354b07cf9f097a244bd6e244891c81c2060c180a6cc450a14a053662a058b1629b31142852816c150c18c150e18c150c18bd43d7af46a252ddbb712d98092e8d8b1625c717465d4a9185c68c185cb8d1a314217ad9b363689836602489c7c89137448982f54290a1702d42f5ef5e8b5f105af6cd9ebd508deaf6cc45a87a2d0b6508d50b50a14a362351371aa5f0d52dc7196264c9954a90a952390aa5e390b1428542844451a336dd4b060358371a458a354a94221c6989a348540e54a8d1a42854b06e3513032651291c45511226d10e228ce1c54648914438d2a18448a31a8948d36887195464c9138711a32244d9b1c4519b1c44e1922448850a85b1b0cc0887548840816bd43d7af46a25225b301c6519952a548a5e2c629122d7a87af5e8d44a5bb76e25b0912d9809122471962654a952297aa142852114bd521162c58a5ea850a14845a946306294638629463060c32354216cd9b0d368983060257a91244e2a54a8891448862134d97af
 | 3 => 0x6cf5b0b50bdb3d6ca0d2a62a950b42a1b2f5e2d428166952a62a85a150f542f5ed978b42a1436508882362f9b8d6ec071038c50a85ea8d28348d5315468b97545d1294438ba32e5d4971c8542134894231a6d48d448869b443882320895232e5d11b205c8101c40e10206c822208d19b44dd8291ac110e20711aa46408284484d0e547081044425bd7b15bb71311f176ea548a7ae050a14bc58b18dd88c1885eb644dd83012d848e20718aa544149038a952a204068d346950b50bc5a1502cd213638d31348499c468d5132684d1a447180e22a889b38a88913668d21367118d286d11436c11291a6d48d44a470f2a70e231ea8e231e84a1b1c3c79b1c71193264cd0f1e7079b285071146448913638a9c1e3c88f4311b3012f448e2271c2a544583d5e35ba912c518f1e88d9b14a072f5111ebd7a894b77adc49746c4b9762c184552a5f2952dd4a97cddf376cc452850fc5af7af624416d9ebd97117aa88d9ebd5ea978b50d97b65ebd53116bdb3688d85af7ad9eb65ef57b054e06a97c358376f15f0e40e102040c58a860c072862bc72870a14365ea4baa5489f306edc6be6e38bb854c58af2e5d4b862850af505cbb140814a91c5d5172e5d5232e5cb8e
 | 4 => 0x62c542060d9520608102f50f623d7a89bb76c2449932c5c3162a54b78af9f308af94be6ebd0b17ee1c0b97105af6d11ebd1711eb650e1c3f702e23616d9ebd88f57a162e142f88f57a932a9c457c354b07c651b862c4ca040c502960c100e70c542152bd48e32a8ca940a51191c6511952894be6ea47315464caf52a108e247151224a90a1622d7b624a51221c85c2150a178e54c4d1a50850a946c4ca246c4c9932a4ca2428542244c06a9603891c468d51224a0da21c489221c8d51a2449192446cd8e326510e2470e1c464892f50ddb3012611b130618a952ddf456ebd5367b11ecb88bc5af5ed97af6cc5c0b5ef45b67b11eb688d9b447abdeb66cf5b2f7b117bd5ebd4a360ddf371ac1bc57cc1f376e38c2362e142f50a1b2f62857a850a4c2a54dd80d62a8c183078c0e3ca8f293c7871846a91a33078f311ac1bbe60c148e50c542f3ca9c2a547981e3c7982954351296ef948e30a8c2942a98aa548471846614af4438c2330a4c181311e8d7cdc4bd6e24c236238f2a3cc180c3c34f0d1a2471862614a16cf5b3636c182f122481c54c482a62a952244c1f3e6e891306edd82834a9c31622d7b67b11e8b50bdeb66c2deb65e858b170c45bd5e2d7b6
 | _ => 0
private def planRawD0G9X18 (i : Nat) : Nat := if i < 4 then planRawD0G9 i else planRawD0G13 (i-4)
private def planRawD0G0X18 (i : Nat) : Nat := if i < 9 then planRawD0G0X9 i else planRawD0G9X18 (i-9)
private def planRawD0G18 (i : Nat) : Nat := match i with
 | 0 => 0x60bd12950a18af8911ea154a25bd6c691a188bdb287abd4bd6089b2936bd1216ca9ebd6c697a388d97935071ea85e85b2830c552054a4c2346618233078c2a3c7919830798aa3c78f1e4e798af60615233080c2a6ca882a46651a28add8105271f3052e15236ca97b852a4ba02e5d19c2e40810384082338f91a33484d0f4670da9445111b2470dbe52c1137523d1156e8949b6089c2354bd42362c11955471baa388541c226488f1e5488f1e207a310a5b8844c041b52210b10abdb0834a82a85e209a30a8540534847a9446c721628542f5038d2362683070c20c300c8830652c03060c191290c1830e30a8c225288398461c39e5478408101cc230e1c39810411aa52a43225218da20c8d1900e5d1971020407201c80820703870e4040f3818da20c50d860c18a0722703870e4440f2a1c3871e1c7950e1c38f10204365f1224b88a583e7adc4a054e18307d1664560c1f3662f624b894a5cb16d9b0b6cd9eb814bd7bf16da20b7b125c47b2dec46cc5b4496d982a7c35bbe991628d60a9c3f7ee140e5ee1b0e50e14365ebd83862818a7608153154a90294081bb1189d3b81addf301cbdc2f6cbd78e4ec5fb74e9d3b760c46a960fa2b01c818a060a18b8
 | 1 => 0x60a143150858a142a50a962c583860c1c3852c582962a503162814aa40a95205280629445cba32e3112a6238717468c388105d0315481420143140c503470c403103154a142a40a1020508102a40245a81a346301a3862854a8b972e8d1a32e84b97465c497425cba32e38617546cda3368d1a1328cd113888d91368c49b368c52a162918b42c58a962c50a9548552a42a509a546912a528952a52c58a25488caa5465123328d19944646223870d9b2244891186d1aa102119c381c4082265523143108e1864619548d0a14665099122d08d1a386213870d1c384489112386114650a1c2870e1a247098f2a6ca0f287049428705231628e0b34a951a448cd23466911a268d193264cda3446d1a344a951b466c923386cda3246ce12247091c3848d92186ca952850e232870e0e2870d943870da34650e142870d9428386140c18a8810704082a54a8710207881014706101c38c248ce12344850c3438612184919c3468e12344848b186868e1868a95264c99c2a5478e184c709183c98f143098e183c60f0454184460c21c0610a121e24181022810e1c0860c0000106041860f548e2be6ea5f3736c14a15ebc9a34669b2842e189a62a89aa4648e1260ddb29
 | 2 => 0x326552a46651991881c2a60a98206080719548d0293664ca34664c993648e09146458a242d0b854e1c2a60c15216085c2154854a11c65899628d19952658993230caa384911224a8e22447091b3670ca23248d924684c185078f213024c184628c0b147858a302d0aa52c5c2150c1421528543150a54a950a542154850a23078f1e5478f183060618548d1293ca91184660c0c3ca951e4478c18366c6181c38c2a4684f183ca0f2a3c78c21308c60c3c7941e1c30f0c30a9518308cc21306108c3034e1c428ce1a382449c3828b8b164058b162cd233485c2a70c153854e10a142e152a60a98216085c2a426912262a919a44690a3466d1a33468d1b366c810208ce1c2e8ce102040b9c2030bb146c51b1528d497525c710466d523385d11c206c80c2070e142040a275e9d3a34ec5197143178e189c6104669523464081c2e84809164081c387081a204081024489091e5448a222c50f16a54a3626919346707115470891223089b1e3d195366ca8f1e5079a628c8aa387102822a889c2268889168ca9354707a32a3d1953284c99325478c52a58a244a94205484ba352890172e80ba32e89509448950a622c52a16a1c3860e1c2860c542862a18b150c1428
 | 3 => 0x62ac4a142c8531163139156acc996424491123d59d46a989c5470d2440695ab40ad52064c8d24348d5aa249121d56489243a4d5133a911963a3c79d4654e2b246520f267479a3a55196346901a48909192448e8f1e58b0f343d5241264c9d1224489264d5ab489052a4824d1a6424d1a562950b18807a448146060c245a33a2449224905231630c8c1870b09122448f3a7451c162ca8b1670b091e3d20a382c515163848b120411d021058108040811628a8b041070e0204082020448a040860916306010208081120c009126d19c4464c9b2448c9934489137eddbb070c4d90203d1953468a985060821203cd0f52e18a962a913154e152244a91b1368ca2a385119c521988710c1106541c429361918710887220ca8306108952a0e2040c441c39b1020da336a8422101c3082818e07106c388281d42840bd3a750804a040a8520162938b14805a862a143860e1fa85edd7b85ebd43050bdc3070e1c2f5ebd83060bd82f70e17a862813a7403100c5e358aa52a55314e813b04ec53a740a502a4ea538e18dd10c40a9519468d41932851a3148058b162d0aa42a1fb17edd8bf62fd42850fd8b16ec5ba86ea1fb150854a970c58a160a142942a11214289119
 | _ => 0
private def planRawD0G22 (i : Nat) : Nat := match i with
 | 0 => 0x64e558a1c61cb854c552964a5cb052a593172c18b172e5fb870a993144ad5a270ad92944c94b146ad5186490c294460f183ca0f2b3c78c213090c183cc95a87efdcb26479c2a3ca0f323c78f283cc95aa30ad22170acc3130ad8a43084c3f73005381629fc0722848944e590a3c79ca448a98aa38ad5296489531488959b46c95975690bab2e8d21d2e88d973a4082b484121d2090e9c4841c32122448952e5c8a1c317b214a958a46386101ead215548cda44688dab28a8e9b2890e244870e2434c589154a89aa543d1a32a70aa23690e943ac920a12448ab649159d1430bb97ea9c2a46e152864e542872b9cb85d0202864a18b972c58b840c99277ee502756a993254c589756ad0b8645cbb148ad51764b94322e5d2242ea0b975080ba448a142e50e59204eacba12e5d5a446c51975080bab2ee19094e9e040722c5381c398ab12244894285cb964c853864254288029c0b1ce190950a1c8a702c62e2ec990c18a84892e5d92b2e5d90922c9c2362a8e3146855a742c992764c53b972855a154c989956ad038568d52a229121a62ac891646502b22692114290e2a464559d42853a156acca04844d1d22848b1562c53148244891268d3264ad58a62ac48e
 | 1 => 0x146c58b161428c461c48918142b660142865e184a90a1d407106911d14285140a146070e257a73cad51e5080c24308d4202ec521d426482132455113a6890f711a3305289bc78f01fb772c1c4672c9fa964a511b72e183f64adc2256a23c09b363478f01bc07f1df377efdfbe8f1e7468d1dfbf6119cc06ec1c408101c385101cc07cddcb960a1bb072bd7b250a17c072d66cd8f0202f8d1a02f5ebdaaf4301cc68cfd83970de0306f0203f8efd4bf64c1ca97101c3172c57468ca1fbf50e542172c9bb960c192950c95a160a50ab4269cb246e18a964c582972c1cb944e15a164ad3bf7e85c3834695b052c8d1a48694a2446ca3262a55a254e15a4626d20710903b1562449b36ad93270fdfb170e153f62c1cb080dd83172e1c408119fbf62e5c2964c94bf64e583140e55a060a5027409dcb25d1a34072e53bf64c5c314eb93b94ec5032569dfb240e15204e8193856813a0648070e7ee448912258478029f8b16fdc895cba38e18b9cb252e54aa70a984070c5c3144e15a972c5532548152356ad120528902b488192b3280cb156658a264e53a7811dcb914fc58e18d44a952e4531122501264ad4a2648d5aa40e1c1962c492a54495a4448922944adcc0
 | 2 => 0x96355317efe30688fc32156e5cc042203b60ea043d721c3875e217ab0cf5c310ebc3b664a04080c217ab88f5e8d46e033d0c19b061c6991a62a950760a5f3e8a35c3f12f9c093091932726058a60dd90a142948b528950a522982b163118916a5b8d38c44b756455057addb0662bc3ab0cf43096ec43b60e21408102980518a86056c157860ca51890a182a80e1c4284311ebd34ad54072e443d6d2e5d210da5886cbe5c48888e8a28c590b3689f376e2d8378b1660b53145a96115f3e0a1c2886d2c5a98a15e850b11f050b105a27c15b0510bd4447af45a26e15e850ad98050a14e16183dbab1a54e3863186a37e351b81c3cb3256ac7aa44adcb9808980e3691cb2646d82f56f5ec41ae1f866cc433d7018d2464c9c9a101d7874221b320e1c3a810a12065ea833662a83a850903870e683af561842848f5b361a718866c1832f0c3899d64ad59354bd5870e1d0875090407501cd0810204a944ddbbe1a711b162e04b05425bb11248eab56c8930562850a442d11b12a51a31488529482c61c36dd8301a55509602470f2cad2241e8d4a4142851b1c30e0e1c142b660bc32a528c4a80e905223a5058b0a15eb70a143360c2582a0ebc388422040a529050a
 | 3 => 0x14245b761162cc1aaa3097c244c51238fab72e601f62c5c0a1830f9f1a34ca464c9c9932c550c3e347058815e860cdd8856c1c3886cbe94b96a1cb89d1e3889712ce0b22223db34a908894982b1489fb28f0200b52c26458a2df45a76a98b6efa9cc982dbcc0a1c28888f6959a42dbbe994e60596142d298142c50b2db4ba52c5b06f166450b102aa4830bc572351aa8cfdf8d70fe6d49a358c61ac5c469b187174901cb92ee18398f3a3b06e394b2811e0296ef9b867ae65d296358b88d36306971832865023c050203c4801c3876c20436652e2440d11fb10ef43af101843665125c41aa98bf8cfc33d0c1a2060cf430e42adcc072858b8621c3bd72dd84599146c67e262bf12795b980e4f0b14f85b05225f381c5d21762a950a6e2c631122d8297d15f0d46e04b71225b891c5d23272c8baa62a850597162067ef43b95e2040a6ec86057a15b060cc15055e1c3885ea25c488859318f0200888f6952b221ed210f5b52972d4a4146dc3916894c57cf85b77d3265316c260b60de6458a1438510f690b61302c40a165c50a1620b52f82c40a8ce8c22f990d388dfb870358cd1aaa30d54fc7113ae593222c54b281023a96e3912b80e5ca26ec18066cca244
 | 4 => 0x1c31f8c583460c4c2e2beb54e9d49b344d39a396395919fbf153238a142a2c06e2c58b191a00c1831b0d183162c1a3448b7cde9cc98358c6133230912247268099fb8702930d1a3130d0cfc3060cf83b90ef5b59a5497c07f5674e114a5e0cf8044b8982cd91182cb78ce67478e2d837a73260b8b32d61b42df45b54e98b9712ce0b22df45a76a985b34c2c47b6695216ddf5399302c47b4acd216ddf4ca7302d298165c50b3194754c66c68c35fc6a96ea0d70fea4d9a35c3f9b5268e40ae3c08080737813aace8a398399d1e3b08af9f0e1112052b34a6d49a1a94d0d2e30e5ee63ce8ebdfc67e1e24b8e1c3877a1e2406c20439a52e58d631834b80a1fb8701e2400e1c3b6101de8b7cde653991a6c613323098afc72565023c04ae1fb814fa2c0142853714f9cb0162c58c703128d18317c51aa9f898ae503862c453e722850a602c53718312a056e603940f43386c1d92872e27478e225c4b367059a54913f642d4b016fa2d3a76a9cc982223da54ac8b6efa64ca61694c972e9458b3043d6d4a5cb16c1bcc8b142c47c662ab9b36a468d366c68c65c31731e3ce60f9f451cdc3070c21eb9972e90d63343440c1a5c60c1830e50ca0408ea1c387e1c409
 | _ => 0
private def planRawD0G18X27 (i : Nat) : Nat := if i < 4 then planRawD0G18 i else planRawD0G22 (i-4)
private def planRawD0G27 (i : Nat) : Nat := match i with
 | 0 => 0x38c4e1c708914716fa64c8af85b0a74dbc516a663098fa02b642d4da98c1f0b6f145a253162b716a5b9428ac5a2a6a62b7166d14c7cc05b07cddf30285190b44c059b522cdb032660467ee06aa9b358bf1a8e32a8ce072f80d9b2f5438fc78eadcbf7c7d88e330124064e0cb754a519d56e52548ca91bf7ec47189d012328ae0e2a1ca1cb964ad79162c15a2366d11c393519539191aa1c4a39d72adf12628e032483dbaa38390a4508541c1c34aaa327cca4304489c1c58e92324478f0b482cb0c1a2bf0b103871111ed9c165b478d56e55114a5e0cf80459a5bb3e7114b03e722984d813aace16ddf53b54c5c5996b0da17329e8c3845c5b4143d30b48288a52f3e0c02e2ccc36ad05c1682850a16c85112e260b3645be8b6a9d30b669850a15c32189a9b98f3a38d62e26d49a35fc6a96ea0d8d3715bb635fc6b752a0e4cca3ce8e99fb7813aace6e39f47b956acc1cde0559d39bcc8b14344814acd21b52686a53432f731e7475e203cb8e1c3877a2044b8f82cd91afe35ba950359a839b40ab3a7369b1a307a5383870f10407971de88101844481669521ae1fd49b343529a183061cbe3af8cfdf877cde65398366c613323094cca047809858a8b0050a
 | 1 => 0x5331f457c8d5388afc49848c8c1864e1c4654aa3468cfd52a7ef9c8a60c2ac78f005ccb532d5316fa2cc99869d38a2dbda98fa6305701939642dbbe8b15f0b52f9837602d8306ec852952e45b7d1326457d162b05629122722d8618ade28b60dc5a960fa63e16c1f3864313269d020391b1aa46a9346b8b7366d48ce230e7b3a04e8f11c447a398398101cb01cc2ac78ee66be7cc07298119ba96ea8c39569993972c932630795a5549121f1ac71468ce0725b94dc3872c978e3cacf315ec1524b6fd8aa7119c0e3f55cab73318a36239940646153664a10a150a51457cddb9c62c5f2b564083964c6a468cfd52a7f35fb846e1c37533a040722e2d3a71660b6f6ad4c7c2e2be16c29b78b15822731dcb216c30d38adc5be8a2d4b098f9f2936e592b562df3716a548b64c85a9b4c1f3e16894d36edc5b7602d83762823b97f366b1a9523381afdc0d55358bf7e39b478ee603d7ac5b0e4b3a740651a2b864a58228eadcb97e3555b9afd8c670fc71eab1dcab98fd8a31cbdcb66ca978e64ad49b70a518e40ad0252ead22b48790172074c9038411a3a8a8e239aa988e333923265163ab5641f23446c724568511b7c54e381e5990f1ec952a9a8d1b88cc5c1c
 | 2 => 0x6cda70889673d9971295210f6960894843696f6ccb97125b665490ab8e850c77eff1316335b36b822960a582c88892e9529622267b3665d289494288e217c45ebe3887bba952892e5cb96f65c4a5117ab968d546349201a3501c38b75233f54aa32f5f5444bb3665d210f7060a51043d892e5c47b2e5ce80e4436cf665bda5125d289110a1802143d6d122597af542488711bf5ea83133ae499372c58d49ae1fa346fd4289c22252a52e2086d66cbd96217d26d4a2086cf623d891d93910bf0526d1043d972e23d10a17cb96f442f7aae03210a2caf96f4421514a23610da23d88d842f6c21436108578842da9cc8b3633f7efea54a935c389ac58c68cfe34780e5bb79d3a747171698b8b329d3982e2dab56a6538b4d8308e2df53c34e2cc99154a9802dbccb4fa60b6115bd38a816a740396c07301cb85acd68e4ee5cac4e9c72064a932040fdc8c5ab63c78f006bf9b1a6c69b3630d7f52a548c35c4d9afe68e6f1e0476d023c780d87339d3a7408d122b31cb63bf7ab5f384f020407235c4db735f8d8d1870e591eac772fe5bf62397b95ed9b2f1c9e0328101c276cdc6b18d51c461aa9fb19afc72972a4726813994071113381c81cab8ee58a07ac57b0
 | 3 => 0x44c14a154c50aa605d1aa2ec149e62c4f1e3ca989e52c112a60a4baa42c55233ca0f1e545cf172e5d09746a9197425d82a445d0970a1840a44146170e1db8e60a988a522c6213cc58892e5c58c2e2449e3ce188922a91a252c0da2528983036a551a46c11225244e2322a511854a8c21546d11b4689491464549c444519c3084c18388c89a22608910a1840a36146110e1d80e528d50a442c61a1224c11228c58c2245523628c51830c470c30247a3386d129286d11b52a4a22364ce23267110f2a707a25250a23246919b448879c3850d9b1e70a93267078f2a48d1c1e4ca8f263c28638204081450585101460f0e1d4aa542872238249934628d891248d95127051416307951225c1c1438626447048e0a1449b2a2478f3828d8b184c48902a10d256aa767c16623dc0c5247368a661b54dbbeb582cd26cbe92f512d1298b11f057adc2b73b018b8a83cb401e3e05ba9351a38d567477cfa65aa73264cc3870da8b16d53994d4b29ca54ce8b1745ab54dbb7a6f9f5344ae3be7d85bb7996a64560c261b4900d9b80ddbda991663061169be8ade63e52a62d9a52dc388d526c68d1addbb7517af813a3c0974a5bd7b56ad59c225d2b3669089783060a5665d9
 | _ => 0
private def planRawD0G31 (i : Nat) : Nat := match i with
 | 0 => 0x4c99c2c4cc18387cdd8b752c0c23469932662c52aa3c7d198307952a4a95f3862a4f1e4ac4f29308d19f3edd8a330a981f5460c37622c63630e151e3ce083154dd82260a4db140952b160e152960a4baa4678f3754a8ba2528881c38810204a410174670c996064810528ce1b446c82320c103f7024810462948f38a87955450a22285149f32a949f626512a227119830c09125288a9c3e65191226078f243c7993265c0b186151c143c7aa1c99fc560ddf307cdd7b87ebd7bf5ee1bbf8cf93317099f2670fd7b87e998b84c9962658d963858b132f4cc532658fdc366cda33f7eb16386ef9bac6cb1fac58b1b2c7ee1ba670c57af5efdc384c9933862c583760997a670f98a65e99c264c14338102028c4c1c3be5efdfc67e29f0b16d9b461c31b361a3473e70257af7e29b8b18bc4894c99c387ee052c58fc70c5831bb1129930b1899c3850c583f8af983e6e81baa70810387cdd4b76095c315ebd7b87ee12a54ac5c314ae12b06ec1031628152a4abd2a550812b154a14206ec14a062802af5efc73762bc68d1c39ba54ae070c4a9468d42a9499608cfb1547cf9f3e7d8b046a8fa83e7cfaa3e64c876ec5c0a602c628127cf8b187c70c3e30bb154a5830
 | 1 => 0xadd88522755b162e11a362dd90652a600760203b710c15b90ec158760218ab722951864ad5b2149052a10c0430102040a54146211288db02a71537621582a0aa51851e5922a54fd1a37070e2a60ac32244e43a9101d808529031b36c83a9101d4ab0e884223a18a14481d4880e88407362152464291a45628e8a46214881814308148c28c34184890e24588145460c0a24480264dc1c36e111562d96b86ecd6af4ec56304ea102a4c814af4cf90984ca0f2554a4f21307d1984495523425cf304670d1040688192070da132c0d11304c792263cc8f38c4a1b6ea580544a429b4414a1b0a3cab11e3d8a054183ad101d388308c3074c2039e1040e0620415074020397103ca860e644071e21b2f50d9b3f6cfe33d7b363457afdb3e98fdc2f70de2af70a1f3152c22a154fd0a17efdb2f6eddfa154e17af8ae18b062dd51a46e0d1a70891375ee14377ec54287c858a154c14af62a90aa4668d2860a919a54689a3624ce31264d89b36c182870850b73469829388c99c544c9aa264d0ad4e816ad709d3b15ae1fad66b59b38cfdf335ab5fb85add3b17115c314ec58264ce1037549902012b56bf7f1858c5a3198d1c31689129d3b87e38c2a54894a94cc58a6
 | 2 => 0x8a357ce80ec68d8d0048a8c2c73f730053f1c39f37b54e64c631a3539a142850b3028550ca74781014289d1e0408d6ea3f71526cd8d323860cfa755ab383cc10204088ade747613a3c0801c4088d004891225ab58f3a747151858b6a3468c743470c7cdc68d7229f8b18d5bb0a7323057efe6d49b522c00cddbc79d1e7078a214a98e3863464e450e7cded4ca7318b88d4e68599182c57e1533280993408d1aa5bb751c38a91a6cd70e234c8e19f3e9d56ace0f14407993a047801e2888b003376f1c3c5101e2887ce60077c2234012d1a479d3a38a7e2c5461631a268ee562c8e222886834687111428c5a30637614e6458aa9fbf99182850a162bf0a142857ce02850a1502b8f01cb940823c0a935c4d8cc58cd8cfdfb18cfe2c00c183066ede3ce9d1c3c510204087ce43060c198308f023c00ea63c072e438810dd9060ca603980e438810fc4895cba0474a9603214e03887cf84081029c0518b98299915f857ce02b76214ca480f9c860ef8437641912272c15860edc40760203a91064cb91c14337102040a62318290af9c052e9233162e1f390cc18408f1e0076e203be10dd9390edd9076ec83b010e191e72c8b977221b880e21b895289b9c46c5f38
 | 3 => 0x70badc04cb5cc54ce50276481f323101cb18d357ce8f1665381322bbb96dc557ec67384d023b4c555cc57cc5c4e54c639872c97af7699a2630bd31e5e9559e3c6141f5f6d9a5595193062a2a2d72adc9f4d35924646109856dd5aa7f1a2b97cd6ad4751dcaf9cce6c064aa3b140e602eb739f326e956478ce55a3550145458792cd6ead81064ad4286abd92b40b90255690ba83c5d21d20a1010426481d20866a732823103441fa4483d92b46e1f9562a9f3764ba74d68ba0288eb6328728602742fd91964e53d48edd82b3e9a03f3ec8cb856866a680919183f19c9d56c14a4351901232fc93248e159d44a4ea142b942156653993e65211426079a243d0999916d68c36b0db0b6aa05a7342b5813a346a98add4a9534e2d38a6cdc58addb7cfa75cab3ad550d32663b98ee07b4229ce0d162dc0f4c44c8e19f3eaa1e6086ad638a9a2c7549c26142b956e55155058aa82c64c843468c903470c843874d8e2448912f1e55ab3a70a9a2c58c823470c78f068d6ad670e18ec6351a3a2bec34ed5370fe6daa8169cd0abdcc75ebe3cd9b6f162b6fdfdb9b52a3f7f369ce0d162d5b972a8798203d3ab1e7470f3044c8f383cc113638976ee70a8c2c54d1631d8c
 | 4 => 0x1f01cb88d6d8d47eaa6c64719f9c7ee1840ab32d5a5339cc5c34d84c6e8a3c07d6a9b7994cdc072c22cc28e592873398b89b1aa5450ca3a850f1e4779261bc6d0212f72f14326af274e9372d5b9f261d5a722a43793a6427935b479d0aae17b3a0cc9af5b477715b465f023bc9d6a0ce80da3baa71dcaf80d57be7ea1cc06b1e9bb6b1d7c069317c050e57288ae504764fedcd55198b5ab1e6538f1b1d47f726c69afdc558cfdc4641015b56b0103540b5db94ed59205cad6c780ef4ce6f15bb3751e2c666b5a407cb5fb5c51e04772b19c099019275ce53b7
 | _ => 0
private def planRawD0G27X36 (i : Nat) : Nat := if i < 4 then planRawD0G27 i else planRawD0G31 (i-4)
private def planRawD0G18X36 (i : Nat) : Nat := if i < 9 then planRawD0G18X27 i else planRawD0G27X36 (i-9)
private def planRawD0G0X36 (i : Nat) : Nat := if i < 18 then planRawD0G0X18 i else planRawD0G18X36 (i-18)
def planRawD0 (i : Nat) : Nat := orbitField (planRawD0G0X36 (i / 512)) (7 * (i % 512)) 7
private def planRawL0 (i : Nat) : Nat := planRawD0 (planRawTop (i / 3) * 3 + i % 3)
def planRaw (i : Nat) : Nat := planRawL0 i
def plan (t j : Nat) : Nat := planRaw (t * 9597 + j)
structure AlphabetScan where
  used : Nat := 0
  next : Nat := 0
  f : Nat := 0
  g : Nat := 0
  result : Nat := 0
  deriving Inhabited

/-- Canonical renaming by first appearance after a permutation of the nine rows. -/
def adapt (src p : Nat) : AlphabetScan :=
  (List.range 15).foldl (fun s i =>
    let x := if i < 9 then digit 3 src (digit 4 p i) else i - 9
    let fresh := !s.used.testBit x
    let y := if fresh then s.next else digit 3 s.f x
    {used := s.used ||| (1 <<< x), next := if fresh then s.next+1 else s.next,
     f := if fresh then s.f ||| (y <<< (3*x)) else s.f,
     g := if fresh then s.g ||| (x <<< (3*y)) else s.g,
     result := if i < 9 then s.result ||| (y <<< (3*i)) else s.result}) {}

def freqSeek (freq : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    let m := (lo+hi)/2
    if freq ≤ (firstInfo m)%16777216 then freqSeek freq n lo m else freqSeek freq n (m+1) hi

def firstData (j : Nat) : Nat :=
  let src := source j
  let counts := (List.range 9).foldl (fun n i => n + (1 <<< (4 * digit 3 src i))) 0
  let info := firstInfo (freqSeek counts 7 0 126)
  let starts := orbitField info 27 24
  let (_,p,q) := (List.range 9).foldl (fun state i =>
    let c := digit 3 src i
    let target := digit 4 state.1 c
    (state.1 + (1 <<< (4*c)), state.2.1 ||| (i <<< (4*target)), state.2.2 ||| (target <<< (4*i)))) (starts,0,0)
  orbitField info 24 3 ||| (p <<< 3) ||| (q <<< 39) |||
    (orbitField info 51 18 <<< 75) ||| (orbitField info 69 18 <<< 93)

def firstAt (j : Nat) : Bool :=
 let z := firstData j
 let f := orbitField z 3 36
 let g := orbitField z 39 36
 let a := orbitField z 75 18
 let b := orbitField z 93 18
 checkPerm 4 9 f g && checkPerm 3 6 a b && matchColumn (source j) (firstLabel (z % 8)) f a

def mate (t src c : Nat) : Nat :=
  let r := firstRowTable (t*6+c)
  if r < 9 then digit 3 src r
  else ((List.range 6).find? (fun a => (List.range 9).all fun r => digit 3 src r != a)).getD 6

def collisionPair (t src k : Nat) : Nat × Nat :=
  let i := pairL k
  let j := pairR k
  (6*i + mate t src j, 6*j + mate t src i)

def depth (v : Nat) : Nat := if v < 16 then 0 else (v-16)/7+1

def move (t state : Nat) : Nat := genTable (t*7 + (state-16)%7)

def fixedMove (t g : Nat) : Bool :=
  let p := genTable (t*7+g)
  let a := adapt (firstLabel t) p
  checkPerm 4 9 p p && checkPerm 3 6 a.f a.g && matchColumn (firstLabel t) (firstLabel t) p a.f

theorem fixedMove_checked (t g : Nat) (ht : t < 8) (hg : g < 7) : fixedMove t g = true := by
  have closed : chunk (fun n => fixedMove (n/7) (n%7)) 0 56 = true := by decide +kernel
  have h := of_chunk closed (j := 7*t+g) (Nat.zero_le _) (by omega)
  have hdiv : (7*t+g)/7 = t := by omega
  have hmod : (7*t+g)%7 = g := by omega
  simpa only [hdiv,hmod] using h

def rootSeek (j : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    let m := (lo+hi)/2
    if j ≤ rootRank m then rootSeek j fuel lo m else rootSeek j fuel (m+1) hi

def rootIndex (t j : Nat) : Nat := rootSeek j 10 (rootStart t) (rootStart (t+1))

/-- A tree entry certifies an immediate collision, equality to a representative,
or one simultaneous row permutation leading to a strictly shallower entry. -/
def secondAt (t j : Nat) : Bool :=
 let z := plan t j
 let s := source j
 if z < 15 then
   let w := collisionPair t s z
   collision (firstLabel t) s w.1 w.2
 else if z = 15 then
   let i := rootIndex t j
   i < 715 && firstLabel t == repA i && s == repB i
 else
   let p := move t z
   let b := adapt s p
   let k := rankCode b.result
   k < 9597 && depth (plan t k) < depth z &&
     checkPerm 3 6 b.f b.g && matchColumn s (source k) p b.f
private theorem decode_colCode (c : Column) : decode (HammingNormalization.colCode c) = c := by
  funext r
  apply Fin.ext
  have hbase : (2 : Nat) ^ (3 * r.val) = 8 ^ r.val := by rw [pow_mul]; rfl
  simp only [decode, symbol, digit, Fin.val_ofNat, Nat.mod_mod, Nat.shiftRight_eq_div_pow, hbase]
  change ((HammingNormalization.colCode c / 8 ^ r.val) % 8) % 6 = (c r).val
  rw [HammingNormalization.colCode_digit, Nat.mod_eq_of_lt (c r).isLt]

private theorem sourceIndex (coverage : HammingNormalization.colCodes = (List.range 9597).map source)
    (c : Column) (h : HammingNormalization.IsRGS c) (hc : 5 ≤ (Finset.univ.image c).card) :
    ∃ j : Nat, j < 9597 ∧ decode (source j) = c := by
  have hm := HammingNormalization.mem_colCodes c h hc
  rw [coverage] at hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
  exact ⟨j, List.mem_range.mp hj, (congrArg decode he).trans (decode_colCode _)⟩

private theorem rowImage (v : Column) (p : Equiv.Perm Row) :
    Finset.univ.image (fun r => v (p r)) = Finset.univ.image v := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨p i, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨p.symm j, by simpa using hj⟩

private theorem firstWitness (j : Nat) (h : firstAt j = true) :
    ∃ p : Equiv.Perm Row, ∃ e : Equiv.Perm Color,
      ∀ r, e (decode (source j) (p r)) = decode (firstLabel (firstData j % 8)) r := by
  simp only [firstAt, Bool.and_eq_true] at h
  exact ⟨_, _, matchColumn_sound h.1.1 h.1.2 h.2⟩


private def outcome (t j : Nat) : Prop :=
  ∃ i : Fin 715, ∃ p : Equiv.Perm Row, ∃ e f : Equiv.Perm Color, ∀ r,
    e (decode (firstLabel t) (p r)) = decode (repA i.val) r ∧
    f (decode (source j) (p r)) = decode (repB i.val) r

set_option maxRecDepth 100000 in
/-- Every descending path in an ordered-pair orbit tree ends at its listed root.
Each edge applies one row permutation and two alphabet permutations. -/
private theorem treeWitness (t : Nat) (ht : t < 8) (checked : ∀ j, j < 9597 → secondAt t j = true)
    (j : Nat) (hj : j < 9597) (hs : separates (decode (firstLabel t)) (decode (source j))) :
    outcome t j := by
  suffices go : ∀ n j, depth (plan t j) = n → j < 9597 →
      separates (decode (firstLabel t)) (decode (source j)) → outcome t j from
    go _ j rfl hj hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hn hj hs
    have h := checked j hj
    simp only [secondAt] at h
    split at h
    · exact False.elim ((collision_sound h) hs)
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨hi,ha⟩,hb⟩ := h
        refine ⟨⟨_, hi⟩, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun r => ?_⟩
        exact ⟨congrFun (congrArg decode ha) r, congrFun (congrArg decode hb) r⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hk, hlt⟩, hf⟩, mb⟩ := h
        have fixed := fixedMove_checked t ((plan t j-16)%7) ht (Nat.mod_lt _ (by decide))
        simp only [fixedMove, Bool.and_eq_true] at fixed
        obtain ⟨⟨hp,he⟩,ma⟩ := fixed
        let p := asPerm 4 9 _ _ hp
        let e := asPerm 3 6 _ _ he
        let f := asPerm 3 6 _ _ hf
        let k := rankCode (adapt (source j) (move t (plan t j))).result
        have ha : ∀ r, e (decode (firstLabel t) (p r)) = decode (firstLabel t) r :=
          matchColumn_sound hp he ma
        have hb : ∀ r, f (decode (source j) (p r)) = decode (source k) r :=
          matchColumn_sound hp hf mb
        have key : depth (plan t k) < n := hlt.trans_eq hn
        obtain ⟨i, q, e', f', hq⟩ := ih _ key k rfl hk (separates_transport p e f ha hb hs)
        refine ⟨i, q.trans p, e.trans e', f.trans f', fun r => ?_⟩
        exact ⟨(congrArg e' (ha (q r))).trans (hq r).1, (congrArg f' (hb (q r))).trans (hq r).2⟩

/-- Reduce any distinguishing pair with at least five colors in each column
to one of the 715 ordered representatives, permuting the rows and renaming each alphabet. -/
theorem reducePair_of
    (coverage : HammingNormalization.colCodes = (List.range 9597).map source)
    (firstOK : ∀ j, j < 9597 → firstAt j = true)
    (secondOK : ∀ t j, t < 8 → j < 9597 → secondAt t j = true)
    (u v : Column) (hu : 5 ≤ (Finset.univ.image u).card) (hv : 5 ≤ (Finset.univ.image v).card)
    (hsep : separates u v) :
    ∃ i : Fin 715, ∃ p : Equiv.Perm Row, ∃ e f : Equiv.Perm Color, ∀ r,
      e (u (p r)) = decode (repA i.val) r ∧ f (v (p r)) = decode (repB i.val) r := by
  let a := HammingNormalization.renumber u
  obtain ⟨j, hj, hsource⟩ := sourceIndex coverage (fun r => a (u r))
    (HammingNormalization.renumber_isRGS u) (hu.trans_eq (HammingNormalization.rename_card u a).symm)
  obtain ⟨p, e, hp⟩ := firstWitness j (firstOK j hj)
  let t := firstData j % 8
  have hu' (r : Row) : a.trans e (u (p r)) = decode (firstLabel t) r := by
    exact (congrArg e (congrFun hsource (p r))).symm.trans (hp r)
  let w : Column := fun r => v (p r)
  let b := HammingNormalization.renumber w
  have hw : 5 ≤ (Finset.univ.image w).card := by
    change 5 ≤ (Finset.univ.image fun r => v (p r)).card
    exact hv.trans_eq (congrArg Finset.card (rowImage v p)).symm
  obtain ⟨k, hk, hsource'⟩ := sourceIndex coverage (fun r => b (w r))
    (HammingNormalization.renumber_isRGS w) (hw.trans_eq (HammingNormalization.rename_card w b).symm)
  have hv' (r : Row) : b (v (p r)) = decode (source k) r := congrFun hsource'.symm r
  have hsep' := separates_transport p (a.trans e) b hu' hv' hsep
  obtain ⟨i, q, g, f, hq⟩ := treeWitness t (Nat.mod_lt _ (by decide)) (fun j hj => secondOK t j (Nat.mod_lt _ (by decide)) hj) k
    hk hsep'
  refine ⟨i, q.trans p, (a.trans e).trans g, b.trans f, fun r => ?_⟩
  simp only [Equiv.trans_apply]
  exact ⟨(congrArg g (hu' (q r))).trans (hq r).1, (congrArg f (hv' (q r))).trans (hq r).2⟩
end HammingOrbit

namespace HammingSymmetry
open HammingExtension

/-- Relabelling the three positions of every word reindexes the same three
summands in every probe response. In particular the first two columns may
be interchanged when selecting representatives. -/
theorem censusAt_permuteCoordinates (rows : Row → TripleWord) (p : Equiv.Perm (Fin 3))
    (hsource : CensusAt rows) : CensusAt (fun r j => rows r (p j)) := by
  let permRows : Row → TripleWord := fun r c => rows r (p c)
  let permWord : TripleWord → TripleWord := fun w c => w (p c)
  have permInj : Function.Injective permWord := by
    intro x y h
    funext c
    simpa only [permWord, p.apply_symm_apply] using congrFun h (p.symm c)
  have move (x : TripleWord) : hits permRows (permWord x) = hits rows x := by
    funext r
    exact Equiv.sum_comp p (fun c => hit (rows r c) (x c))
  have transfer {v : Row → ℤ} (hr : realizes rows v) : realizes permRows v := by
    obtain ⟨x, y, h⟩ := hr
    exact ⟨permWord x, permWord y, fun r => by rw [move, move]; exact h r⟩
  intro hnew
  have hinj : Function.Injective (hits rows) := by
    intro x y he
    apply permInj
    exact hnew (by change hits permRows (permWord x) = hits permRows (permWord y); rw [move, move, he])
  obtain ⟨hu, he⟩ := hsource hinj
  exact ⟨fun i => transfer (hu i),
    fun i j k hij hik hjk => (he i j k hij hik hjk).imp transfer (Or.imp transfer transfer)⟩

end HammingSymmetry

namespace HammingFinish

open HammingExtension HammingSymmetry

abbrev Column := Row → Color

def mkRows (a b c : Column) : Row → TripleWord := fun r => ![a r, b r, c r]

def PairCensus (a b : Column) : Prop :=
  ∀ c : Column, 5 ≤ (Finset.univ.image c).card → CensusAt (mkRows a b c)

private theorem row_image (c : Column) (p : Equiv.Perm Row) :
    Finset.univ.image (fun r => c (p r)) = Finset.univ.image c := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨p r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨p.symm r, by simpa using hr⟩

theorem pairCensus_transport {a b a' b' : Column} (p : Equiv.Perm Row)
    (e f : Equiv.Perm Color) (ha : ∀ r, e (a (p r)) = a' r)
    (hb : ∀ r, f (b (p r)) = b' r) (h : PairCensus a' b') : PairCensus a b := by
  intro c hc
  let c' : Column := fun r => c (p r)
  have hc' : 5 ≤ (Finset.univ.image c').card := by
    simpa only [c', row_image] using hc
  apply censusAt_transport p (![e.symm, f.symm, Equiv.refl Color]) _ (h c' hc')
  intro r j
  fin_cases j
  · change a (p r) = e.symm (a' r)
    rw [← ha, Equiv.symm_apply_apply]
  · change b (p r) = f.symm (b' r)
    rw [← hb, Equiv.symm_apply_apply]
  · rfl

theorem pairCensus_swap {a b : Column} (h : PairCensus a b) : PairCensus b a := by
  intro c hc
  have hperm := censusAt_permuteCoordinates (mkRows a b c) (Equiv.swap (0 : Fin 3) 1) (h c hc)
  have he : (fun r j => mkRows a b c r (Equiv.swap (0 : Fin 3) 1 j)) = mkRows b a c := by
    funext r j
    fin_cases j <;> rfl
  exact he ▸ hperm

private theorem decode_colCode (c : Column) :
    HammingOrbit.decode (HammingNormalization.colCode c) = c := by
  funext r
  apply Fin.ext
  have hbase : (2 : Nat) ^ (3 * r.val) = 8 ^ r.val := by rw [pow_mul]; rfl
  simp only [HammingOrbit.decode, HammingOrbit.symbol, HammingOrbit.digit,
    Fin.val_ofNat, Nat.mod_mod, Nat.shiftRight_eq_div_pow, hbase]
  change ((HammingNormalization.colCode c / 8 ^ r.val) % 8) % 6 = (c r).val
  rw [HammingNormalization.colCode_digit, Nat.mod_eq_of_lt (c r).isLt]

theorem pairCensus_of_columns (a b : Column) (code : Nat → Nat)
    (coverage : HammingNormalization.colCodes = (List.range 9597).map code)
    (localProof : ∀ k : Nat, k < 9597 → CensusAt (mkRows a b (HammingOrbit.decode (code k)))) :
    PairCensus a b := by
  intro c hc
  let e := HammingNormalization.renumber c
  let c' : Column := fun r => e (c r)
  have hcard : 5 ≤ (Finset.univ.image c').card := by
    change 5 ≤ (Finset.univ.image (fun r => e (c r))).card
    rwa [HammingNormalization.rename_card]
  have hm := HammingNormalization.mem_colCodes c' (HammingNormalization.renumber_isRGS c) hcard
  rw [coverage] at hm
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
  have hd : HammingOrbit.decode (code j) = c' := (congrArg HammingOrbit.decode he).trans (decode_colCode _)
  have atCanon : CensusAt (mkRows a b c') := hd ▸ localProof j (List.mem_range.mp hj)
  apply censusAt_transport (Equiv.refl Row) (![Equiv.refl Color, Equiv.refl Color, e.symm]) _ atCanon
  intro r i
  fin_cases i
  · rfl
  · rfl
  · change c r = e.symm (e (c r))
    exact (e.symm_apply_apply (c r)).symm

private theorem first_two_separate (rows : Row → TripleWord) (inj : Function.Injective (hits rows)) :
    HammingOrbit.separates (fun r => rows r 0) (fun r => rows r 1) := by
  intro x y h
  let u : TripleWord := ![x.1, x.2, 0]
  let v : TripleWord := ![y.1, y.2, 0]
  have hu : hits rows u = hits rows v := by
    funext r
    have hr := congrFun h r
    change ((if rows r 0 = x.1 then 1 else 0) + (if rows r 1 = x.2 then 1 else 0) : Nat) =
      (if rows r 0 = y.1 then 1 else 0) + (if rows r 1 = y.2 then 1 else 0) at hr
    have hz := congrArg (fun n : Nat => (n : ℤ)) hr
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hz
    rw [hits, hits, Fin.sum_univ_three, Fin.sum_univ_three]
    change hit (rows r 0) x.1 + hit (rows r 1) x.2 + hit (rows r 2) 0 =
      hit (rows r 0) y.1 + hit (rows r 1) y.2 + hit (rows r 2) 0
    exact congrArg (· + hit (rows r 2) 0) hz
  have hv := inj hu
  exact Prod.ext (congrFun hv (0 : Fin 3)) (congrFun hv (1 : Fin 3))

theorem census_of_pairs (repA repB : Nat → Nat)
    (reducePair : ∀ u v : Column, 5 ≤ (Finset.univ.image u).card →
      5 ≤ (Finset.univ.image v).card → HammingOrbit.separates u v →
      ∃ i : Fin 715, ∃ p : Equiv.Perm Row, ∃ e f : Equiv.Perm Color, ∀ r,
        e (u (p r)) = HammingOrbit.decode (repA i.val) r ∧
        f (v (p r)) = HammingOrbit.decode (repB i.val) r)
    (verified : ∀ i : Fin 715, PairCensus
      (HammingOrbit.decode (repA i.val)) (HammingOrbit.decode (repB i.val))) :
    Census := by
  intro rows hinj
  let a : Column := fun r => rows r 0
  let b : Column := fun r => rows r 1
  let c : Column := fun r => rows r 2
  obtain ⟨i,p,e,f,ht⟩ := reducePair a b (five_colors rows hinj 0) (five_colors rows hinj 1)
    (first_two_separate rows hinj)
  have h := pairCensus_transport p e f (fun r => (ht r).1) (fun r => (ht r).2) (verified i)
  have hAt := h c (five_colors rows hinj 2)
  have he : mkRows a b c = rows := by
    funext r j
    fin_cases j <;> rfl
  exact (he ▸ hAt) hinj

end HammingFinish

namespace HammingSwap
def swapData (i : Nat) : Nat :=
  let chunk := match i / 24 with
    | 0 => 0x1dc58ee800000000000000000000000000000000000022084fa93f015500000000000000000000000000000281d0af800000000000000000000011b80fc000000000000000000000000000000000000047dc4ea0000000
    | 1 => 0x1f60c918000000001ad2f08000000000000000000000000000000000000000000000000006819040800000001a63b7802dbea50708067000000000000000000000000000000000000000000000000000
    | 2 => 0x909920000000000000000709364800000007cfe3da000000007a224f000000012dccb864d125b01f272d200000000000000000000000000000000000000000000411e5a10000000000000003e50d320000000
    | 3 => 0x6d908c6000000000000000000000000000000000000000000000000002557d3d21f04443000000000000000000000076859b6016dd4f838494481444a229dca5e700000000000000000000000000000
    | 4 => 0x5e80578000000000000008b4a15e000000011b8053000000002fbe1fa00000000000000000000000000000013b1300000000000000000000000062715d0000000058984aa00000000000000000000001966a2e0000000
    | 5 => 0x101234c00000000000000000000000000000001b93581d8c85a000000000000000edf9620004c9a8850a5853b232bf0b1c985c00000000000000166500b8000000000000003e70164107410900d8055800000000000000
    | 6 => 0x8bd115c000000032b4454166622080000000000000000000000000000000000000100872000000000000000000000017ec9d00000000000000000000000f85cb400000000
    | 7 => 0xed865ec049350600000000000000269105a4000000000000004ce309d80000000000000000000001116137000000000000000fe8807a2508caa0000000000cd3a6000007025078bc128284dd353c2d00000000
    | 8 => 0xf9e547800000000000000000000000000001340a60d35272d40000000000000000000000000000000668fe0000000091f807c0000000ff0607e000000002a9f6ec7ab3d48246c00f00000003f0001e41f800ec3b761ce
    | 9 => 0x1248629a56747b000000000000000123842580000001fdf113e0000000000000003f122512ddab7e00000001f2aacb00000000000000000000004d616e08000000000000004ff699e00000000000000000000000000000
    | 10 => 0x49687100000000fe9a32e3579221000000000000000000000000000001b6fc1300000000000000036dfa150000000000000000000000000000000000003f01e1fc00000009add1d600000000db721840c9d23a0000000
    | 11 => 0xdb8717c74cba3000000001b79f1500000000000000000000000000000000000003f840b8000000000000000000000000000000000000871f8514c2997a03e16070d03b0970000000000000000000000367522d
    | 12 => 0x1b1b10100000000000000035b81f4047705380000000fe1c254000000001051198000000000000000000000000000025cb0504000000000000000000000000000001b9014a00000001722128800000006a504a00000000
    | 13 => 0x514565446a50014207c00900000002c6ab7343b10006ceb806f03ee4d30017c34000000000000000016a940801682a10a7c26c000000016530f880000001d8800dc000000000000000000000013d416e0000000
    | 14 => 0x6c6c03a218a01400000002f0026e4946f9ec0000000000000000000000000000000000001dc50bd01b002e800000000000000239d09c88d309b40000000000000000000000000000000000000000000
    | 15 => 0x96d698106e7c60000000000000000000000000000002371e518fe0727a352f9f500ffd1b0d0ce9c85c974bc00000004b51ca280000000687c03c314a015079f27c8b91003400000000000000
    | 16 => 0x7f7c44c0000000000000009d89d9f00000000245a3700000000000000000000000000000000000002e7ea8d070156226a576106b5505620fe82a0000000000000003c1504e000000000000000000000000000000000000
    | 17 => 0x42ba327000000002e4889326a0ed501cfb39400000000000000000000009903a54000000036288490000000436f226c7a093640000000000000000000000000000099ee9a800000001f19a6480000000205ca8e
    | 18 => 0x103362d8cabb45068a18a401f48ee1a18425000000005c9106c000000006d448380000000185d1bc0000000000000000000000000000000000003e404b080000000000000023b003f000000007d983a4000000081d629a
    | 19 => 0x4075ec3b41c7220000000000000001b8e67d0e7de328000000034338230621c640b92e058000000000000001d28c6200000000000000000000000000000000000000000000000000000000004c1a657400000000000000
    | 20 => 0x1ec749f6080da00000000000000029a02d86d6840200000004cd1098800000000000000000000000000000e7e73ac0000000000000000000000000000014a321436e1c2f055ce6a8dc1786000000000000000
    | 21 => 0x5f700db800000006d4401c1f0200b681903a1da6972800cb9a27685d790000000038402f013441728e861590000000024902a4000000000000000000000000000000000000000000012000081293c75400000009762150
    | 22 => 0x10fd41d87c1a0d1a06d12203598df441ecd49e5e665000000000000000049446da3832668fe91320000000000000000ba42a301c2958623f28290000000000000012dd130000000001b5a00e0882004c00000004a3a0f4
    | 23 => 0x11d670e000000003e7dd160000000124800da4fe87680000000fe760771dbb4e8801f81ac00000009ab01671248100000000000000000000006726a30928c50d1305c9e86e0000000061aa7080000000000000036a6848
    | 24 => 0x8dc000400f6392000000049f8093829582906d443dc00000000000000000000001c34242000000000000000db7b18012852362f28ab100000001fddc7a9f80d92a0fc6c8f05496820db7b8ad3399b7a4134d8f
    | 25 => 0x38402d4000000000000001b360ff824902991c1025e7f441291ab80f7809008c800000002e8c258070815aa4fe854847dc00a3b8b1d000000003ee081a4000000096e412e053d0598db187f9356027e99b412d
    | 26 => 0x70b760891cb0a0feee3c4fc06c824cef6bf800000006d5841000000001b56138001ec3f06d8c03400000000ef727c038b96e8000000036a200710fb003438d81ca4f95398000000068190350019733c00000007685d6f
    | 27 => 0x4ab88d0000000004bd1da00000001b54622893c30e8000000000000000000000340e32380c9b1b200000003e36cc70818ea281c2da040a9f0e31b75911000000000000000000000000000000000000000000000000000
    | 28 => 0x5460590db607f5338c25800000007efc032a6a3048c1c5c9e20000000178c42d0e25a44c686e88c2e4f43306d7a81830d536805b6c7e0e430ff070d066009288e81c3457a000000000000000bc989e8fee42c0359e20f
    | 29 => 0xb72930189623200000000f85818b40ec2341c32202092d0d7000000000000000049247a000000000000000db6006400cd1f6000000012360021da6c73c000000093f9971
    | _ => 0
  HammingOrbit.digit 29 chunk (i % 24)
end HammingSwap

namespace HammingSwap

open HammingFinish HammingOrbit

def retained (i : Nat) : Bool := swapData i == 0

private def inverse (w n p : Nat) : Nat :=
  (List.range n).foldl (fun d i => d + (i <<< (w * getPerm w n p i))) 0

private def unpackRows : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, code, rows, acc =>
    let j := code % (n+1)
    let row := rows[j]?.getD 0
    unpackRows n (code / (n+1)) (rows.eraseIdx j) (acc + (row <<< (4*(8-n))))

private def rename (src dst p : Nat) : Nat :=
  (List.range 6).foldl (fun acc color =>
    let atRow := fun i => symbol src (getPerm 4 9 p i)
    let r := (List.range 9).find? (fun i => atRow i == color)
    let label := match r with
      | some i => symbol dst i
      | none => ((List.range 6).find? fun a =>
          (List.range 9).all (fun i => symbol dst i != a)).getD 0
    acc + (label <<< (3*color))) 0

private def swapped (a b : Nat → Nat) (i : Nat) : Bool :=
  let z := swapData i - 1
  let j := z % 1024
  let p := unpackRows 9 (z / 1024) (List.range 9) 0
  let e := rename (b i) (a j) p
  let g := rename (a i) (b j) p
  j < 715 && retained j && checkPerm 4 9 p (inverse 4 9 p) &&
    checkPerm 3 6 e (inverse 3 6 e) && checkPerm 3 6 g (inverse 3 6 g) &&
    matchColumn (b i) (a j) p e && matchColumn (a i) (b j) p g

def checkAt (a b : Nat → Nat) (i : Nat) : Bool := retained i || swapped a b i

theorem all_pairs_of_retained (a b : Nat → Nat)
    (checked : ∀ i : Nat, i < 715 → checkAt a b i = true)
    (done : ∀ i : Fin 715, retained i.val = true → PairCensus (decode (a i.val)) (decode (b i.val))) :
    ∀ i : Fin 715, PairCensus (decode (a i.val)) (decode (b i.val)) := by
  intro i
  have hb := checked i.val i.isLt
  simp only [checkAt, Bool.or_eq_true] at hb
  rcases hb with h | h
  · exact done i h
  · simp only [swapped, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hi,hr⟩,hp⟩,he⟩,hf⟩,ha⟩,hb⟩ := h
    have moved := pairCensus_transport _ _ _ (matchColumn_sound hp he ha)
      (matchColumn_sound hp hf hb) (done ⟨_, hi⟩ hr)
    exact pairCensus_swap moved

end HammingSwap

namespace HammingFinish

open HammingExtension HammingSymmetry

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem swaps_checked :
    HammingOrbit.chunk (HammingSwap.checkAt HammingOrbit.repA HammingOrbit.repB) 0 715 = true := by
  decide +kernel

end HammingFinish

namespace HammingOrbit
def orbitBlock (P : Nat → Bool) (k : Nat) : Bool := chunk P (128*k) (min 128 (9597-128*k))

theorem byOrbitBlocks {P : Nat → Bool} (allBlocks : ∀ k, k < 75 → orbitBlock P k = true)
    (j : Nat) (hj : j < 9597) : P j = true := by
  have h := allBlocks (j/128) (by omega)
  apply of_chunk (P := P) (start := 128*(j/128)) (len := min 128 (9597-128*(j/128))) h <;> omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og0b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 0) k = true := by
  interval_cases k <;> decide +kernel
private theorem og0all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 0) k = true :=
  if h0 : k < 8 then og0b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og0b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og0b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og0b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og0b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og0b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og0b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og0b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og0b8 k (Nat.le_of_not_gt h7) h8 else
  og0b9 k (Nat.le_of_not_gt h8) hk
theorem second0Checked (j : Nat) (hj : j < 9597) : (secondAt 0) j = true := byOrbitBlocks og0all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og1b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 1) k = true := by
  interval_cases k <;> decide +kernel
private theorem og1all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 1) k = true :=
  if h0 : k < 8 then og1b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og1b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og1b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og1b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og1b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og1b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og1b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og1b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og1b8 k (Nat.le_of_not_gt h7) h8 else
  og1b9 k (Nat.le_of_not_gt h8) hk
theorem second1Checked (j : Nat) (hj : j < 9597) : (secondAt 1) j = true := byOrbitBlocks og1all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og2b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 2) k = true := by
  interval_cases k <;> decide +kernel
private theorem og2all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 2) k = true :=
  if h0 : k < 8 then og2b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og2b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og2b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og2b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og2b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og2b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og2b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og2b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og2b8 k (Nat.le_of_not_gt h7) h8 else
  og2b9 k (Nat.le_of_not_gt h8) hk
theorem second2Checked (j : Nat) (hj : j < 9597) : (secondAt 2) j = true := byOrbitBlocks og2all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og3b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 3) k = true := by
  interval_cases k <;> decide +kernel
private theorem og3all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 3) k = true :=
  if h0 : k < 8 then og3b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og3b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og3b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og3b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og3b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og3b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og3b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og3b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og3b8 k (Nat.le_of_not_gt h7) h8 else
  og3b9 k (Nat.le_of_not_gt h8) hk
theorem second3Checked (j : Nat) (hj : j < 9597) : (secondAt 3) j = true := byOrbitBlocks og3all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og4b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 4) k = true := by
  interval_cases k <;> decide +kernel
private theorem og4all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 4) k = true :=
  if h0 : k < 8 then og4b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og4b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og4b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og4b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og4b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og4b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og4b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og4b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og4b8 k (Nat.le_of_not_gt h7) h8 else
  og4b9 k (Nat.le_of_not_gt h8) hk
theorem second4Checked (j : Nat) (hj : j < 9597) : (secondAt 4) j = true := byOrbitBlocks og4all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og5b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 5) k = true := by
  interval_cases k <;> decide +kernel
private theorem og5all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 5) k = true :=
  if h0 : k < 8 then og5b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og5b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og5b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og5b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og5b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og5b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og5b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og5b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og5b8 k (Nat.le_of_not_gt h7) h8 else
  og5b9 k (Nat.le_of_not_gt h8) hk
theorem second5Checked (j : Nat) (hj : j < 9597) : (secondAt 5) j = true := byOrbitBlocks og5all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og6b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 6) k = true := by
  interval_cases k <;> decide +kernel
private theorem og6all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 6) k = true :=
  if h0 : k < 8 then og6b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og6b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og6b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og6b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og6b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og6b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og6b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og6b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og6b8 k (Nat.le_of_not_gt h7) h8 else
  og6b9 k (Nat.le_of_not_gt h8) hk
theorem second6Checked (j : Nat) (hj : j < 9597) : (secondAt 6) j = true := byOrbitBlocks og6all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og7b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock (secondAt 7) k = true := by
  interval_cases k <;> decide +kernel
private theorem og7all (k : Nat) (hk : k < 75) : orbitBlock (secondAt 7) k = true :=
  if h0 : k < 8 then og7b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og7b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og7b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og7b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og7b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og7b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og7b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og7b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og7b8 k (Nat.le_of_not_gt h7) h8 else
  og7b9 k (Nat.le_of_not_gt h8) hk
theorem second7Checked (j : Nat) (hj : j < 9597) : (secondAt 7) j = true := byOrbitBlocks og7all j hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b0 (k : Nat) (h : 0 ≤ k) (q : k < 8) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b1 (k : Nat) (h : 8 ≤ k) (q : k < 16) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b2 (k : Nat) (h : 16 ≤ k) (q : k < 24) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b3 (k : Nat) (h : 24 ≤ k) (q : k < 32) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b4 (k : Nat) (h : 32 ≤ k) (q : k < 40) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b5 (k : Nat) (h : 40 ≤ k) (q : k < 48) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b6 (k : Nat) (h : 48 ≤ k) (q : k < 56) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b7 (k : Nat) (h : 56 ≤ k) (q : k < 64) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b8 (k : Nat) (h : 64 ≤ k) (q : k < 72) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem og8b9 (k : Nat) (h : 72 ≤ k) (q : k < 75) : orbitBlock firstAt k = true := by
  interval_cases k <;> decide +kernel
private theorem og8all (k : Nat) (hk : k < 75) : orbitBlock firstAt k = true :=
  if h0 : k < 8 then og8b0 k (Nat.zero_le _) h0 else
  if h1 : k < 16 then og8b1 k (Nat.le_of_not_gt h0) h1 else
  if h2 : k < 24 then og8b2 k (Nat.le_of_not_gt h1) h2 else
  if h3 : k < 32 then og8b3 k (Nat.le_of_not_gt h2) h3 else
  if h4 : k < 40 then og8b4 k (Nat.le_of_not_gt h3) h4 else
  if h5 : k < 48 then og8b5 k (Nat.le_of_not_gt h4) h5 else
  if h6 : k < 56 then og8b6 k (Nat.le_of_not_gt h5) h6 else
  if h7 : k < 64 then og8b7 k (Nat.le_of_not_gt h6) h7 else
  if h8 : k < 72 then og8b8 k (Nat.le_of_not_gt h7) h8 else
  og8b9 k (Nat.le_of_not_gt h8) hk
theorem firstChecked (j : Nat) (hj : j < 9597) : firstAt j = true := byOrbitBlocks og8all j hj
theorem secondChecked : ∀ t j : Nat, t < 8 → j < 9597 → secondAt t j = true
| 0, j, _, hj => second0Checked j hj
| 1, j, _, hj => second1Checked j hj
| 2, j, _, hj => second2Checked j hj
| 3, j, _, hj => second3Checked j hj
| 4, j, _, hj => second4Checked j hj
| 5, j, _, hj => second5Checked j hj
| 6, j, _, hj => second6Checked j hj
| 7, j, _, hj => second7Checked j hj
| t+8, _, h, _ => by omega

/-- Complete orbit certificate for the first two columns of nine probes. -/
theorem reducePair
    (u v : Column) (hu : 5 ≤ (Finset.univ.image u).card) (hv : 5 ≤ (Finset.univ.image v).card)
    (hsep : separates u v) :
    ∃ i : Fin 715, ∃ p : Equiv.Perm Row, ∃ e f : Equiv.Perm Color, ∀ r,
      e (u (p r)) = decode (repA i.val) r ∧ f (v (p r)) = decode (repB i.val) r :=
  reducePair_of sourceList firstChecked secondChecked u v hu hv hsep
end HammingOrbit

namespace HammingFinish

open HammingExtension HammingSymmetry

def sameAlphabetSize (a b : Column) : Bool :=
  decide ((Finset.univ.image a).card = (Finset.univ.image b).card)

theorem sameAlphabetSize_comm (a b : Column) :
    sameAlphabetSize a b = sameAlphabetSize b a := by
  simp only [sameAlphabetSize, eq_comm]

theorem sameAlphabetSize_transport {a b a' b' : Column} (p : Equiv.Perm Row)
    (e f : Equiv.Perm Color) (ha : ∀ r, e (a (p r)) = a' r)
    (hb : ∀ r, f (b (p r)) = b' r) :
    sameAlphabetSize a b = sameAlphabetSize a' b' := by
  have eqA : (Finset.univ.image a').card = (Finset.univ.image a).card := by
    rw [← funext ha, HammingNormalization.rename_card, row_image]
  have eqB : (Finset.univ.image b').card = (Finset.univ.image b).card := by
    rw [← funext hb, HammingNormalization.rename_card, row_image]
  simp only [sameAlphabetSize, eqA, eqB]

theorem no_nine_of_pair_class (same : Bool)
    (firstOK : ∀ j, j < 9597 → HammingOrbit.firstAt j = true)
    (secondOK : ∀ t j, t < 8 → j < 9597 → HammingOrbit.secondAt t j = true)
    (verified : ∀ i : Fin 715,
      let a := HammingOrbit.decode (HammingOrbit.repA i.val)
      let b := HammingOrbit.decode (HammingOrbit.repB i.val)
      sameAlphabetSize a b = same → PairCensus a b)
    (R : Row → FullWord)
    (h : sameAlphabetSize (fun r => R r 0) (fun r => R r 1) = same) :
    ¬ Function.Injective (fun w : FullWord => fun r => hammingDist w (R r)) := by
  apply no_nine_rows_of R
  let rows : Row → TripleWord := fun r i => R r i.castSucc
  change CensusAt rows
  intro hinj
  let a : Column := fun r => rows r 0
  let b : Column := fun r => rows r 1
  let c : Column := fun r => rows r 2
  obtain ⟨i,p,e,f,ht⟩ :=
    HammingOrbit.reducePair_of HammingOrbit.sourceList firstOK secondOK a b
      (five_colors rows hinj 0) (five_colors rows hinj 1) (first_two_separate rows hinj)
  have ha := fun r => (ht r).1
  have hb := fun r => (ht r).2
  have hclass : sameAlphabetSize (HammingOrbit.decode (HammingOrbit.repA i.val))
      (HammingOrbit.decode (HammingOrbit.repB i.val)) = same :=
    (sameAlphabetSize_transport p e f ha hb).symm.trans h
  have hc := pairCensus_transport p e f ha hb (verified i hclass) c (five_colors rows hinj 2)
  have he : mkRows a b c = rows := by
    funext r j
    fin_cases j <;> rfl
  exact (he ▸ hc) hinj

end HammingFinish

namespace HammingSwap

open HammingFinish HammingOrbit

def alphabetClass (i : Nat) : Bool := sameAlphabetSize (decode (repA i)) (decode (repB i))
def retainedClass (same : Bool) (i : Nat) : Bool := retained i && (alphabetClass i == same)

theorem all_pairs_of_retained_class (same : Bool)
    (checked : ∀ i : Nat, i < 715 → checkAt repA repB i = true)
    (done : ∀ i : Fin 715, retainedClass same i.val = true →
      PairCensus (decode (repA i.val)) (decode (repB i.val))) :
    ∀ i : Fin 715, alphabetClass i.val = same →
      PairCensus (decode (repA i.val)) (decode (repB i.val)) := by
  intro i hc
  have hh := checked i.val i.isLt
  simp only [checkAt, Bool.or_eq_true] at hh
  rcases hh with h | h
  · exact done i (by simp [retainedClass, h, hc])
  · simp only [swapped, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hi,hr⟩,hp⟩,he⟩,hf⟩,ha⟩,hb⟩ := h
    have hpa := matchColumn_sound hp he ha
    have hpb := matchColumn_sound hp hf hb
    have hclass := sameAlphabetSize_transport _ _ _ hpa hpb
    have vsame : sameAlphabetSize (decode (repB i.val)) (decode (repA i.val)) = same :=
      (sameAlphabetSize_comm _ _).trans hc
    have done' := done ⟨_, hi⟩ (Bool.and_eq_true_iff.mpr ⟨hr, by
      exact beq_iff_eq.mpr (hclass.symm.trans vsame)⟩)
    exact pairCensus_swap (pairCensus_transport _ _ _ hpa hpb done')

end HammingSwap

namespace HammingFinish

open HammingExtension HammingSymmetry HammingOrbit

set_option maxHeartbeats 800000 in
theorem no_nine_from_class_certificates (same : Bool)
    (firstOK : ∀ j, j < 9597 → firstAt j = true)
    (secondOK : ∀ t j, t < 8 → j < 9597 → secondAt t j = true)
    (numericOK : ∀ i : Fin 715, HammingSwap.retainedClass same i.val = true →
      ∀ j, j < 9597 → CensusAt (mkRows (decode (repA i.val))
        (decode (repB i.val)) (decode (source j))))
    (R : HammingExtension.Row → FullWord)
    (h : sameAlphabetSize (fun r => R r 0) (fun r => R r 1) = same) :
    ¬ Function.Injective (fun w : FullWord => fun r => hammingDist w (R r)) := by
  apply no_nine_of_pair_class same firstOK secondOK _ R h
  apply HammingSwap.all_pairs_of_retained_class same
  · intro j hj
    exact of_chunk swaps_checked (Nat.zero_le j) (by simpa using hj)
  · intro i hi
    exact pairCensus_of_columns _ _ source sourceList (numericOK i hi)

end HammingFinish

namespace HammingMask

open HammingNormalization

/-- Pack booleans with the head in the least-significant bit. -/
def pack : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (pack l)

lemma testBit_pack (l : List Bool) (k : Fin l.length) :
    (pack l).testBit k.val = l[k.val] := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons b l ih =>
    cases k using Fin.cases with
    | zero => simp [pack]
    | succ k => simpa [pack, Nat.testBit_bit_succ] using ih k

lemma pack_lt (l : List Bool) : pack l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    cases b <;> simp [pack, Nat.bit, pow_succ] <;> omega

def decode (code : ℕ) : Column := fun r => Fin.ofNat 6 (code / 8 ^ r.val % 8)

theorem decode_colCode (col : Column) : decode (colCode col) = col := by
  funext r
  simp [decode, colCode_digit]

def fiberMask (col : Column) (a : Fin 6) : ℕ :=
  pack (List.ofFn fun r : Fin 9 => decide (col r = a))

theorem testBit_fiberMask (col : Column) (a : Fin 6) (r : Fin 9) :
    (fiberMask col a).testBit r.val = decide (col r = a) := by
  simpa only [fiberMask, List.getElem_ofFn] using
    testBit_pack (List.ofFn fun i : Fin 9 => decide (col i = a))
      ⟨r.val, by simpa only [List.length_ofFn] using r.isLt⟩

theorem fiberMask_lt (col : Column) (a : Fin 6) : fiberMask col a < 512 := by
  simpa [fiberMask] using pack_lt (List.ofFn fun i : Fin 9 => decide (col i = a))

def planeFor (cs : List ℕ) (r : Fin 9) (b : Fin 3) : ℕ :=
  pack (cs.map fun row => ((decode row r).val).testBit b.val)

def plane := planeFor colCodes

private theorem planeFor_spec (cs : List ℕ) (r : Fin 9) (b : Fin 3) (k : Fin cs.length) :
    (planeFor cs r b).testBit k.val = ((decode cs[k.val] r).val).testBit b.val := by
  simpa only [planeFor, List.getElem_map] using
    testBit_pack (cs.map fun row => ((decode row r).val).testBit b.val)
      ⟨k.val, by simpa only [List.length_map] using k.isLt⟩

theorem plane_spec (r : Fin 9) (b : Fin 3) (k : Fin colCodes.length) :
    (plane r b).testBit k.val = ((decode colCodes[k.val] r).val).testBit b.val := by
  exact planeFor_spec _ _ _ _

private def keep (univ bits : ℕ) (want : Bool) := if want then bits else univ ^^^ bits

private lemma testBit_keep {univ k : ℕ} (hu : univ.testBit k = true) (bits : ℕ) (want : Bool) :
    (keep univ bits want).testBit k = decide (bits.testBit k = want) := by
  cases want <;> cases h : bits.testBit k <;> simp [keep, Nat.testBit_xor, hu, h]

private def intersect (univ : ℕ) (xs : List ℕ) := xs.foldr (· &&& ·) univ

private lemma intersect_iff {univ k : ℕ} (hu : univ.testBit k = true) (xs : List ℕ) :
    (intersect univ xs).testBit k = true ↔ ∀ a ∈ xs, a.testBit k = true := by
  induction xs with
  | nil => simp [intersect, hu]
  | cons b xs ih =>
    simpa only [intersect, List.foldr_cons, Nat.testBit_and, Bool.and_eq_true,
      List.forall_mem_cons] using and_congr_right (fun _ : b.testBit k = true => ih)

private lemma of_intersect {univ k : ℕ} {xs : List ℕ}
    (h : (intersect univ xs).testBit k = true) {a : ℕ} (ha : a ∈ xs) : a.testBit k = true := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have hh : b.testBit k = true ∧ (intersect univ xs).testBit k = true := by
      simpa [intersect, Nat.testBit_and] using h
    rcases List.mem_cons.mp ha with he | he
    · simpa [he] using hh.1
    · exact ih hh.2 he

private def unite (xs : List ℕ) := xs.foldr (· ||| ·) 0

private lemma of_unite {k : ℕ} {xs : List ℕ} (h : (unite xs).testBit k = true) :
    ∃ a ∈ xs, a.testBit k = true := by
  induction xs with
  | nil => simp [unite] at h
  | cons b xs ih =>
    have hh : b.testBit k = true ∨ (unite xs).testBit k = true := by
      simpa [unite, Nat.testBit_or] using h
    rcases hh with hb | ht
    · exact ⟨b, List.mem_cons.mpr (.inl rfl), hb⟩
    · obtain ⟨a,ha,hb⟩ := ih ht
      exact ⟨a, List.mem_cons_of_mem _ ha, hb⟩

/-- Bit vectors indexed by canonical columns, computed from three color-bit
planes for each of the nine probe rows. -/
def rowEqual (univ : ℕ) (planes : Fin 9 → Fin 3 → ℕ) (r : Fin 9) (a : Fin 6) : ℕ :=
  intersect univ (List.ofFn fun b : Fin 3 => keep univ (planes r b) (a.val.testBit b.val))

def maskColumnsWith (univ : ℕ) (planes : Fin 9 → Fin 3 → ℕ) (m : ℕ) : ℕ :=
  unite (List.ofFn fun a : Fin 6 =>
    intersect univ (List.ofFn fun r : Fin 9 =>
      keep univ (rowEqual univ planes r a) (m.testBit r.val)))

private theorem color_of_bits : ∀ x y : Fin 6,
    (∀ b : Fin 3, x.val.testBit b.val = y.val.testBit b.val) → x = y := by decide +kernel

private lemma rowEqual_spec {univ : ℕ} {planes : Fin 9 → Fin 3 → ℕ} {k : ℕ}
    (hu : univ.testBit k = true) (col : Column)
    (hs : ∀ r b, (planes r b).testBit k = (col r).val.testBit b.val)
    (r : Fin 9) (a : Fin 6) :
    (rowEqual univ planes r a).testBit k = decide (col r = a) := by
  have he : (rowEqual univ planes r a).testBit k = true ↔ col r = a := by
    rw [rowEqual, intersect_iff hu]
    constructor
    · intro h
      apply color_of_bits
      intro b
      have hb := h _ (List.mem_ofFn.mpr ⟨b, rfl⟩)
      simpa [testBit_keep hu, hs] using hb
    · intro h t ht
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ht
      simp [testBit_keep hu, hs, h]
  by_cases h : col r = a
  · simpa [h] using he.mpr h
  · have hn := mt he.mp h
    simpa [h] using Bool.eq_false_of_not_eq_true hn

/-- A set bit certifies that at least one of the six colors has exactly the
given nine-row incidence mask. The bit planes may be supplied by any verified table. -/
theorem maskColumnsWith_sound {univ : ℕ} {planes : Fin 9 → Fin 3 → ℕ} {m k : ℕ}
    (hm : m < 512) (hu : univ.testBit k = true) (col : Column)
    (hs : ∀ r b, (planes r b).testBit k = (col r).val.testBit b.val)
    (h : (maskColumnsWith univ planes m).testBit k = true) :
    ∃ a : Fin 6, fiberMask col a = m := by
  obtain ⟨entry,hen,he⟩ := of_unite h
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hen
  refine ⟨a, Nat.eq_of_testBit_eq ?_⟩
  intro j
  by_cases hj : j < 9
  · let r : Fin 9 := ⟨j, hj⟩
    have hrow := of_intersect he (List.mem_ofFn.mpr ⟨r,rfl⟩)
    have hmatch : decide (col r = a) = m.testBit r.val := by
      simpa only [testBit_keep hu, decide_eq_true_eq, rowEqual_spec hu col hs] using hrow
    exact (testBit_fiberMask col a r).trans hmatch
  · have hz : (512 : ℕ) ≤ 2 ^ j := by
      have hj' : 9 ≤ j := by omega
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hj'
    rw [Nat.testBit_eq_false_of_lt ((fiberMask_lt col a).trans_le hz),
      Nat.testBit_eq_false_of_lt (hm.trans_le hz)]

end HammingMask

namespace HammingMask

def planeEntry : ℕ → ℕ → ℕ
  | 0, 0 => 0x0
  | 0, 1 => 0x0
  | 0, 2 => 0x0
  | 1, 0 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 1 => 0x0
  | 1, 2 => 0x0
  | 2, 0 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000
  | 2, 1 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2, 2 => 0x0
  | 3, 0 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffc000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffff0000
  | 3, 1 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3, 2 => 0x0
  | 4, 0 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000003ffffffffffffffffffffffffffff80000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000001ffffffffffffffffffffffffffffc00000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000ffffffffffffffffffffffffffffe00000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000007ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000003fff800000000000000000000000000000001fffc0007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000ffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000003fff8000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000001ffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000fffe000000000000000000000000000000007fff000000000000000000000000000000003fff8000fffe
  | 4, 1 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffc0000000ffffffffffffffffffffffffffffe00000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffff80000001ffffffffffffffffffffffffffffc0000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffff00000003ffffffffffffffffffffffffffff80000001ffffffffffffffffffffffffffffc00000000000
  | 4, 2 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5, 0 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffe0000000000000000001ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffe0000000000000000001ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffe0000000000000000001ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffe0000000000000000001ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffe0000000000000000001ffffffffffffffffffe0000000000000000001ffffffffffffffffffe000fff8003ffffffffffffffffffc001fff0007ffffffffffffffffff8003ffe000000000000000000000000000000000000000000000000000000000fffffffffffffffffff0000000000000000000fffffffffffffffffff0000000000000000000fffffffffffffffffff0007ffc001ffffffffffffffffffe000fff8003ffffffffffffffffffc001fff0000000000000000000000000000000000000000000000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff8003ffe000fffffffffffffffffff0007ffc001ffffffffffffffffffe000fff8000000000000000000000000000000000000000000000000000000003ffffffffffffffffffc0000000000000000003ffffffffffffffffffc0000000000000000003ffffffffffffffffffc001fff0007ffffffffffffffffff8003ffe000fffffffffffffffffff0007ffc001ffffffffffffffffffe000fff80000010002fffffffffffffffffff0007ffc00000080010000000000000000000000000000000000000000000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff8003ffe000fffffffffffffffffff0007ffc001ffffffffffffffffffe000fff8003ffffffffffffffffffc001fff00000020005ffffffffffffffffffe000fff80000010002000000000000000000000000000000000000000000000000000000fffffffffffffffffff0000000000000000000fffffffffffffffffff0000000000000000000fffffffffffffffffff0007ffc001ffffffffffffffffffe000fff8003ffffffffffffffffffc001fff0007ffffffffffffffffff8003ffe0000004000bffffffffffffffffffc001fff00000020005ffffffffffffffffffe000fff800000100020005
  | 5, 1 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000001ffffffffffffffffffffff0000003fffffffffffffffffffffe0000007fffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000ffffffffffffffffffffff8000001ffffffffffffffffffffff0000003fffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000007fffffffffffffffffffffc000000ffffffffffffffffffffff8000001ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000003fffffffffffffffffffffe0000007fffffffffffffffffffffc000000ffffffffffffffffffffff8000001ffffffffffffffffffffff0000003ffe7ffcffffffffffffffffffffff8000001fff3ffe0000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000007fffffffffffffffffffffc000000ffffffffffffffffffffff8000001ffffffffffffffffffffff0000003fffffffffffffffffffffe0000007ffcfff9ffffffffffffffffffffff0000003ffe7ffc000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000ffffffffffffffffffffff8000001ffffffffffffffffffffff0000003fffffffffffffffffffffe0000007fffffffffffffffffffffc000000fff9fff3fffffffffffffffffffffe0000007ffcfff9ffffffffffffffffffffff0000003ffe7ffcfff8
  | 5, 2 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6, 0 => 0x1ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000001ffffffffe000000000000000001ff801ff800000000001ff801ff800000000001ff801ff800000000001ff801ff801ffffffffe000000001ffffffffe000000001ffffffffe000000000000000001ff801ff800000000001ff801ff800000000001ff801ff800000000001ff801ff801ffffffffe000000001ffffffffe000000001ffffffffe000000000000000001ff801ff800000000001ff801ff800000000001ff801ff800000000001ff801ff801ffffffffe000000001ffffffffe000000001ffffffffe000000000000000001ff801ff800000000001ff801ff800000000001ff801ff800000000001ff801ff801ffffffffe000000001ffffffffe000000001ffffffffe000000000000000001ff801ff800000000001ff801ff800000000001ff801ff800000000001ff801ff800000000001ff801ff801ffaffd7fe8000000003ff003ff003ff5ffaffd0000000007fe007fe007febff5ffafffffffff000000000fffffffff000000000fffffffff000000000000000000ffc00ffc00000000000ffc00ffc00000000000ffc00ffc00000000000ffc00ffc00000000000ffc00ffc00ffd7febff4000000001ff801ff801ffaffd7fe8000000003ff003ff003ff5ffaffd7ffffffff8000000007ffffffff8000000007ffffffff8000000000000000007fe007fe000000000007fe007fe000000000007fe007fe000000000007fe007fe000000000007fe007fe007febff5ffa000000000ffc00ffc00ffd7febff4000000001ff801ff801ffaffd7febffffffffc000000003ffffffffc000000003ffffffffc000000000000000003ff003ff000000000003ff003ff000000000003ff003ff000000000003ff003ff000000000003ff003ff003ff5ffaffd0000000007fe007fe007febff5ffa000000000ffc00ffc00ffd7febff4000000001ff801ff801ffaffd7febff47fe8000000000ffc00ffc00ffd7febff5ffa3ff47ffffffff8000000007ffffffff8000000007ffffffff8000000000000000007fe007fe000000000007fe007fe000000000007fe007fe000000000007fe007fe000000000007fe007fe007febff5ffa000000000ffc00ffc00ffd7febff4000000001ff801ff801ffaffd7fe8000000003ff003ff003ff5ffaffd7fe8ffd0000000001ff801ff801ffaffd7febff47fe8fffffffff000000000fffffffff000000000fffffffff000000000000000000ffc00ffc00000000000ffc00ffc00000000000ffc00ffc00000000000ffc00ffc00000000000ffc00ffc00ffd7febff4000000001ff801ff801ffaffd7fe8000000003ff003ff003ff5ffaffd0000000007fe007fe007febff5ffaffd1ffa0000000003ff003ff003ff5ffaffd7fe8ffd0000000001ff801ff801ffaffd7febff47fe8ffd0
  | 6, 1 => 0x1fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000000000000001fffffffffffffffffe000000000000000000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000000000000001fffffffffffffffffe000000000000000000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000000000000001fffffffffffffffffe000000000000000000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000000000000001fffffffffffffffffe000000000000000000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000001ffffe00000000000001ffffe00001ffcffe7ff0000000003ffffc00003ff9ffcffe0000000007ffff800007ff3ff9ffc000000000000000000ffffffffffffffffff000000000000000000000000000fffff00000000000000fffff00000000000000fffff00000000000000fffff00000000000000fffff00000ffe7ff3ff8000000001ffffe00001ffcffe7ff0000000003ffffc00003ff9ffcffe0000000000000000007fffffffffffffffff8000000000000000000000000007ffff800000000000007ffff800000000000007ffff800000000000007ffff800000000000007ffff800007ff3ff9ffc000000000fffff00000ffe7ff3ff8000000001ffffe00001ffcffe7ff0000000000000000003fffffffffffffffffc000000000000000000000000003ffffc00000000000003ffffc00000000000003ffffc00000000000003ffffc00000000000003ffffc00003ff9ffcffe0000000007ffff800007ff3ff9ffc000000000fffff00000ffe7ff3ff8000000001ffffe00001ffcffe7ff3ff9fff3000000000fffff00000ffe7ff3ff9ffcfff98000000000000000007fffffffffffffffff8000000000000000000000000007ffff800000000000007ffff800000000000007ffff800000000000007ffff800000000000007ffff800007ff3ff9ffc000000000fffff00000ffe7ff3ff8000000001ffffe00001ffcffe7ff0000000003ffffc00003ff9ffcffe7ff3ffe6000000001ffffe00001ffcffe7ff3ff9fff3000000000000000000ffffffffffffffffff000000000000000000000000000fffff00000000000000fffff00000000000000fffff00000000000000fffff00000000000000fffff00000ffe7ff3ff8000000001ffffe00001ffcffe7ff0000000003ffffc00003ff9ffcffe0000000007ffff800007ff3ff9ffcffe7ffcc000000003ffffc00003ff9ffcffe7ff3ffe6000000001ffffe00001ffcffe7ff3ff9fff3ffe7
  | 6, 2 => 0x1fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001fffffffffffffffffe000000000000000000000000000000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001fffffffffffffffffe000000000000000000000000000000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001fffffffffffffffffe000000000000000000000000000000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001fffffffffffffffffe000000000000000000000000000000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001fffffffffffffffffe000000000000000000000000000000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001ffffffffe0000000001ffffffffe00000000000000000003ffffffffc00000000000000000007ffffffff80000000000000000000ffffffffffffffffff000000000000000000000000000000000000fffffffff0000000000fffffffff0000000000fffffffff0000000000fffffffff0000000000fffffffff00000000000000000001ffffffffe00000000000000000003ffffffffc00000000000000000007fffffffffffffffff8000000000000000000000000000000000007ffffffff80000000007ffffffff80000000007ffffffff80000000007ffffffff80000000007ffffffff80000000000000000000fffffffff00000000000000000001ffffffffe00000000000000000003fffffffffffffffffc000000000000000000000000000000000003ffffffffc0000000003ffffffffc0000000003ffffffffc0000000003ffffffffc0000000003ffffffffc00000000000000000007ffffffff80000000000000000000fffffffff00000000000000000001ffffffffe000000000000000000000000000fffffffff0000000000000000000000000007fffffffffffffffff8000000000000000000000000000000000007ffffffff80000000007ffffffff80000000007ffffffff80000000007ffffffff80000000007ffffffff80000000000000000000fffffffff00000000000000000001ffffffffe00000000000000000003ffffffffc000000000000000000000000001ffffffffe000000000000000000000000000ffffffffffffffffff000000000000000000000000000000000000fffffffff0000000000fffffffff0000000000fffffffff0000000000fffffffff0000000000fffffffff00000000000000000001ffffffffe00000000000000000003ffffffffc00000000000000000007ffffffff8000000000000000000000000003ffffffffc000000000000000000000000001ffffffffe0000000000000000000000000000000
  | 7, 0 => 0x1f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f800501405015f81f81f80050140501405702b815ff03f03f000a0280a0280ae05702bfe07e07e00140501405015c0ae057fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc00280a0280afc0fc0fc00280a0280afc0fc0fc00280a0280afc0fc0fc00280a0280afc0fc0fc00280a0280a02b815c0aff81f81f80050140501405702b815ff03f03f000a0280a0280ae05702bfe07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e001405014057e07e07e001405014057e07e07e001405014057e07e07e001405014057e07e07e00140501405015c0ae057fc0fc0fc00280a0280a02b815c0aff81f81f80050140501405702b815ff03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f000a0280a02bf03f03f000a0280a02bf03f03f000a0280a02bf03f03f000a0280a02bf03f03f000a0280a0280ae05702bfe07e07e00140501405015c0ae057fc0fc0fc00280a0280a02b815c0aff81f81f80050140501405702b815c0af815ffc0fc0fc00280a0280a02b815c0ae057c0affe07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e07e001405014057e07e07e001405014057e07e07e001405014057e07e07e001405014057e07e07e00140501405015c0ae057fc0fc0fc00280a0280a02b815c0aff81f81f80050140501405702b815ff03f03f000a0280a0280ae05702b815f02bff81f81f80050140501405702b815c0af815ffc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc00280a0280afc0fc0fc00280a0280afc0fc0fc00280a0280afc0fc0fc00280a0280afc0fc0fc00280a0280a02b815c0aff81f81f80050140501405702b815ff03f03f000a0280a0280ae05702bfe07e07e00140501405015c0ae05702be057ff03f03f000a0280a0280ae05702b815f02bff81f81f80050140501405702b815c0af815f02bf
  | 7, 1 => 0x1ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe0000601806018001ffe0000601806018067033819c003ffc0000c0300c0300ce0670338007ff8000180601806019c0ce067000fff000000fff000000fff000000fff000000fff000000fff000000fff0000300c0300c000fff0000300c0300c000fff0000300c0300c000fff0000300c0300c000fff0000300c0300c033819c0ce001ffe0000601806018067033819c003ffc0000c0300c0300ce0670338007ff8000007ff8000007ff8000007ff8000007ff8000007ff8000007ff80001806018060007ff80001806018060007ff80001806018060007ff80001806018060007ff8000180601806019c0ce067000fff0000300c0300c033819c0ce001ffe0000601806018067033819c003ffc000003ffc000003ffc000003ffc000003ffc000003ffc000003ffc0000c0300c030003ffc0000c0300c030003ffc0000c0300c030003ffc0000c0300c030003ffc0000c0300c0300ce0670338007ff8000180601806019c0ce067000fff0000300c0300c033819c0ce001ffe0000601806018067033819c0cf819f000fff0000300c0300c033819c0ce067c0cf8007ff8000007ff8000007ff8000007ff8000007ff8000007ff8000007ff80001806018060007ff80001806018060007ff80001806018060007ff80001806018060007ff8000180601806019c0ce067000fff0000300c0300c033819c0ce001ffe0000601806018067033819c003ffc0000c0300c0300ce067033819f033e001ffe0000601806018067033819c0cf819f000fff000000fff000000fff000000fff000000fff000000fff000000fff0000300c0300c000fff0000300c0300c000fff0000300c0300c000fff0000300c0300c000fff0000300c0300c033819c0ce001ffe0000601806018067033819c003ffc0000c0300c0300ce0670338007ff8000180601806019c0ce067033e067c003ffc0000c0300c0300ce067033819f033e001ffe0000601806018067033819c0cf819f033f
  | 7, 2 => 0x1ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1ffe000001f87e1f87e1f80fc07e03ffc000003f0fc3f0fc3f01f80fc07ff8000007e1f87e1f87e03f01f80fff000000fff000000fff000000fff000000fff000000fff000000fff000000fc3f0fc3f0fff000000fc3f0fc3f0fff000000fc3f0fc3f0fff000000fc3f0fc3f0fff000000fc3f0fc3f0fc07e03f01ffe000001f87e1f87e1f80fc07e03ffc000003f0fc3f0fc3f01f80fc07ff8000007ff8000007ff8000007ff8000007ff8000007ff8000007ff8000007e1f87e1f87ff8000007e1f87e1f87ff8000007e1f87e1f87ff8000007e1f87e1f87ff8000007e1f87e1f87e03f01f80fff000000fc3f0fc3f0fc07e03f01ffe000001f87e1f87e1f80fc07e03ffc000003ffc000003ffc000003ffc000003ffc000003ffc000003ffc000003f0fc3f0fc3ffc000003f0fc3f0fc3ffc000003f0fc3f0fc3ffc000003f0fc3f0fc3ffc000003f0fc3f0fc3f01f80fc07ff8000007e1f87e1f87e03f01f80fff000000fc3f0fc3f0fc07e03f01ffe000001f87e1f87e1f80fc07e03f007e00fff000000fc3f0fc3f0fc07e03f01f803f007ff8000007ff8000007ff8000007ff8000007ff8000007ff8000007ff8000007e1f87e1f87ff8000007e1f87e1f87ff8000007e1f87e1f87ff8000007e1f87e1f87ff8000007e1f87e1f87e03f01f80fff000000fc3f0fc3f0fc07e03f01ffe000001f87e1f87e1f80fc07e03ffc000003f0fc3f0fc3f01f80fc07e00fc01ffe000001f87e1f87e1f80fc07e03f007e00fff000000fff000000fff000000fff000000fff000000fff000000fff000000fc3f0fc3f0fff000000fc3f0fc3f0fff000000fc3f0fc3f0fff000000fc3f0fc3f0fff000000fc3f0fc3f0fc07e03f01ffe000001f87e1f87e1f80fc07e03ffc000003f0fc3f0fc3f01f80fc07ff8000007e1f87e1f87e03f01f80fc01f803ffc000003f0fc3f0fc3f01f80fc07e00fc01ffe000001f87e1f87e1f80fc07e03f007e00fc00
  | 8, 0 => 0x1555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555505415054155555555550541505415555555555054150541555555555505415054155555555555555555555555555555555555555555555555555555555555555550541505415555555555054150541555555555505415054155555555550541505415555555555555555555555555555555555555555555555555555555555555555054150541555555555505415054155555555550541505415555555555054150541555555555555555555555555555555555555555555555555555555555555555505415054155555555550541505415555555555054150541555555555505415054155555555555555555555555555555555555555555555555555555555555555550541505415555555555054150541555555555505415054155555555550541505415555555555054150541500a805402aaaaaaaaaa0a82a0a82a01500a8055555555554150541505402a01500aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0a805402a015555555555054150541500a805402aaaaaaaaaa0a82a0a82a01500a80555555555555555555555555555555555555555555555555555555555555555541505415055555555554150541505555555555415054150555555555541505415055555555554150541505402a01500aaaaaaaaaa82a0a82a0a805402a015555555555054150541500a805402aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a82a0a82aaaaaaaaaa0a82a0a82aaaaaaaaaa0a82a0a82aaaaaaaaaa0a82a0a82aaaaaaaaaa0a82a0a82a01500a8055555555554150541505402a01500aaaaaaaaaa82a0a82a0a805402a015555555555054150541500a805402a005400aaaaaaaaaa82a0a82a0a805402a015002a00555555555555555555555555555555555555555555555555555555555555555541505415055555555554150541505555555555415054150555555555541505415055555555554150541505402a01500aaaaaaaaaa82a0a82a0a805402a015555555555054150541500a805402aaaaaaaaaa0a82a0a82a01500a805400a8015555555555054150541500a805402a005400aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0aaaaaaaaaa82a0a82a0a805402a015555555555054150541500a805402aaaaaaaaaa0a82a0a82a01500a8055555555554150541505402a01500a8015002aaaaaaaaaa0a82a0a82a01500a805400a8015555555555054150541500a805402a005400a800
  | 8, 1 => 0x6186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186018060180618618618601806018061861861860180601806186186186018060180618618618618618618618618618618618618618618618618618618618618618601806018061861861860180601806186186186018060180618618618601806018061861861861861861861861861861861861861861861861861861861861861860180601806186186186018060180618618618601806018061861861860180601806186186186186186186186186186186186186186186186186186186186186186018060180618618618601806018061861861860180601806186186186018060180618618618618618618618618618618618618618618618618618618618618618601806018061861861860180601806186186186018060180618618618601806018061861861860180601806003001800c30c30c30c0300c0300c0060030018618618618060180601800c0060030c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300c0300c030c30c30c300c0300c030c30c30c300c0300c030c30c30c300c0300c030c30c30c300c0300c03001800c0061861861860180601806003001800c30c30c30c0300c0300c00600300186186186186186186186186186186186186186186186186186186186186186180601806018618618618060180601861861861806018060186186186180601806018618618618060180601800c0060030c30c30c300c0300c03001800c0061861861860180601806003001800c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c0300c0300c30c30c30c0300c0300c30c30c30c0300c0300c30c30c30c0300c0300c30c30c30c0300c0300c0060030018618618618060180601800c0060030c30c30c300c0300c03001800c0061861861860180601806003001800c00180030c30c30c300c0300c03001800c006000c00186186186186186186186186186186186186186186186186186186186186186180601806018618618618060180601861861861806018060186186186180601806018618618618060180601800c0060030c30c30c300c0300c03001800c0061861861860180601806003001800c30c30c30c0300c0300c006003001800300061861861860180601806003001800c00180030c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c300c0300c030c30c30c300c0300c030c30c30c300c0300c030c30c30c300c0300c030c30c30c300c0300c03001800c0061861861860180601806003001800c30c30c30c0300c0300c0060030018618618618060180601800c0060030006000c30c30c30c0300c0300c006003001800300061861861860180601806003001800c0018003000
  | 8, 2 => 0x186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186186186186186186186186186186186186186186186186186186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186186186186186186186186186186186186186186186186186186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186186186186186186186186186186186186186186186186186186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186186186186186186186186186186186186186186186186186186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f86186186187e1f87e1f87fc3fe1ff0c30c30c30fc3f0fc3f0ff87fc3fe1861861861f87e1f87e1ff0ff87fc30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc3fe1ff0ff86186186187e1f87e1f87fc3fe1ff0c30c30c30fc3f0fc3f0ff87fc3fe1861861861861861861861861861861861861861861861861861861861861861f87e1f87e1861861861f87e1f87e1861861861f87e1f87e1861861861f87e1f87e1861861861f87e1f87e1ff0ff87fc30c30c30c3f0fc3f0fc3fe1ff0ff86186186187e1f87e1f87fc3fe1ff0c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30fc3f0fc3f0c30c30c30fc3f0fc3f0c30c30c30fc3f0fc3f0c30c30c30fc3f0fc3f0c30c30c30fc3f0fc3f0ff87fc3fe1861861861f87e1f87e1ff0ff87fc30c30c30c3f0fc3f0fc3fe1ff0ff86186186187e1f87e1f87fc3fe1ff0ffe1ffc30c30c30c3f0fc3f0fc3fe1ff0ff87ff0ffe1861861861861861861861861861861861861861861861861861861861861861f87e1f87e1861861861f87e1f87e1861861861f87e1f87e1861861861f87e1f87e1861861861f87e1f87e1ff0ff87fc30c30c30c3f0fc3f0fc3fe1ff0ff86186186187e1f87e1f87fc3fe1ff0c30c30c30fc3f0fc3f0ff87fc3fe1ffc3ff86186186187e1f87e1f87fc3fe1ff0ffe1ffc30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc30c30c30c3f0fc3f0fc3fe1ff0ff86186186187e1f87e1f87fc3fe1ff0c30c30c30fc3f0fc3f0ff87fc3fe1861861861f87e1f87e1ff0ff87fc3ff87ff0c30c30c30fc3f0fc3f0ff87fc3fe1ffc3ff86186186187e1f87e1f87fc3fe1ff0ffe1ffc3ff
  | _, _ => 0

def compactPlanes (r : Fin 9) (b : Fin 3) : ℕ := planeEntry r.val b.val

def planeCheck (k : ℕ) : Bool :=
  let label := HammingRank.unrank k
  (List.range 9).all fun r =>
    let digit := ((label >>> (3*r)) % 8) % 6
    (List.range 3).all fun b => (planeEntry r b).testBit k == digit.testBit b

def planeBlock (base count : ℕ) : Bool := (List.range count).all fun j => planeCheck (base + j)

end HammingMask

namespace HammingMask


set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified0 : planeBlock 0 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified1 : planeBlock 64 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified2 : planeBlock 128 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified3 : planeBlock 192 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified4 : planeBlock 256 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified5 : planeBlock 320 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified6 : planeBlock 384 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified7 : planeBlock 448 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified8 : planeBlock 512 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified9 : planeBlock 576 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified10 : planeBlock 640 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified11 : planeBlock 704 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified12 : planeBlock 768 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified13 : planeBlock 832 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified14 : planeBlock 896 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified15 : planeBlock 960 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified16 : planeBlock 1024 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified17 : planeBlock 1088 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified18 : planeBlock 1152 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified19 : planeBlock 1216 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified20 : planeBlock 1280 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified21 : planeBlock 1344 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified22 : planeBlock 1408 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified23 : planeBlock 1472 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified24 : planeBlock 1536 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified25 : planeBlock 1600 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified26 : planeBlock 1664 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified27 : planeBlock 1728 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified28 : planeBlock 1792 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified29 : planeBlock 1856 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified30 : planeBlock 1920 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified31 : planeBlock 1984 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified32 : planeBlock 2048 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified33 : planeBlock 2112 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified34 : planeBlock 2176 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified35 : planeBlock 2240 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified36 : planeBlock 2304 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified37 : planeBlock 2368 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified38 : planeBlock 2432 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified39 : planeBlock 2496 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified40 : planeBlock 2560 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified41 : planeBlock 2624 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified42 : planeBlock 2688 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified43 : planeBlock 2752 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified44 : planeBlock 2816 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified45 : planeBlock 2880 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified46 : planeBlock 2944 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified47 : planeBlock 3008 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified48 : planeBlock 3072 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified49 : planeBlock 3136 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified50 : planeBlock 3200 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified51 : planeBlock 3264 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified52 : planeBlock 3328 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified53 : planeBlock 3392 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified54 : planeBlock 3456 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified55 : planeBlock 3520 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified56 : planeBlock 3584 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified57 : planeBlock 3648 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified58 : planeBlock 3712 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified59 : planeBlock 3776 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified60 : planeBlock 3840 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified61 : planeBlock 3904 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified62 : planeBlock 3968 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified63 : planeBlock 4032 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified64 : planeBlock 4096 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified65 : planeBlock 4160 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified66 : planeBlock 4224 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified67 : planeBlock 4288 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified68 : planeBlock 4352 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified69 : planeBlock 4416 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified70 : planeBlock 4480 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified71 : planeBlock 4544 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified72 : planeBlock 4608 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified73 : planeBlock 4672 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified74 : planeBlock 4736 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified75 : planeBlock 4800 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified76 : planeBlock 4864 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified77 : planeBlock 4928 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified78 : planeBlock 4992 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified79 : planeBlock 5056 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified80 : planeBlock 5120 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified81 : planeBlock 5184 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified82 : planeBlock 5248 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified83 : planeBlock 5312 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified84 : planeBlock 5376 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified85 : planeBlock 5440 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified86 : planeBlock 5504 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified87 : planeBlock 5568 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified88 : planeBlock 5632 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified89 : planeBlock 5696 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified90 : planeBlock 5760 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified91 : planeBlock 5824 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified92 : planeBlock 5888 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified93 : planeBlock 5952 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified94 : planeBlock 6016 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified95 : planeBlock 6080 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified96 : planeBlock 6144 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified97 : planeBlock 6208 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified98 : planeBlock 6272 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified99 : planeBlock 6336 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified100 : planeBlock 6400 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified101 : planeBlock 6464 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified102 : planeBlock 6528 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified103 : planeBlock 6592 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified104 : planeBlock 6656 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified105 : planeBlock 6720 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified106 : planeBlock 6784 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified107 : planeBlock 6848 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified108 : planeBlock 6912 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified109 : planeBlock 6976 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified110 : planeBlock 7040 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified111 : planeBlock 7104 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified112 : planeBlock 7168 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified113 : planeBlock 7232 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified114 : planeBlock 7296 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified115 : planeBlock 7360 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified116 : planeBlock 7424 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified117 : planeBlock 7488 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified118 : planeBlock 7552 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified119 : planeBlock 7616 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified120 : planeBlock 7680 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified121 : planeBlock 7744 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified122 : planeBlock 7808 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified123 : planeBlock 7872 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified124 : planeBlock 7936 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified125 : planeBlock 8000 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified126 : planeBlock 8064 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified127 : planeBlock 8128 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified128 : planeBlock 8192 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified129 : planeBlock 8256 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified130 : planeBlock 8320 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified131 : planeBlock 8384 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified132 : planeBlock 8448 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified133 : planeBlock 8512 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified134 : planeBlock 8576 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified135 : planeBlock 8640 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified136 : planeBlock 8704 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified137 : planeBlock 8768 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified138 : planeBlock 8832 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified139 : planeBlock 8896 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified140 : planeBlock 8960 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified141 : planeBlock 9024 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified142 : planeBlock 9088 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified143 : planeBlock 9152 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified144 : planeBlock 9216 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified145 : planeBlock 9280 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified146 : planeBlock 9344 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified147 : planeBlock 9408 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified148 : planeBlock 9472 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem verified149 : planeBlock 9536 61 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem joinVerified {s n m : ℕ} (hx : planeBlock s n = true)
    (hy : planeBlock (s+n) m = true) : planeBlock s (n+m) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases hn : j < n
  · exact List.all_eq_true.mp hx j (List.mem_range.mpr hn)
  · have hm : j-n < m := by omega
    have he := List.all_eq_true.mp hy (j-n) (List.mem_range.mpr hm)
    have hsum : s+n+(j-n) = s+j := by omega
    simpa only [hsum] using he

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem allVerified : planeBlock 0 9597 = true :=
  (joinVerified (s := 0) (n := 4800) (m := 4797) (joinVerified (s := 0) (n := 2368) (m := 2432) (joinVerified (s := 0) (n := 1152) (m := 1216) (joinVerified (s := 0) (n := 576) (m := 576) (joinVerified (s := 0) (n := 256) (m := 320) (joinVerified (s := 0) (n := 128) (m := 128) (joinVerified (s := 0) (n := 64) (m := 64) verified0 verified1) (joinVerified (s := 128) (n := 64) (m := 64) verified2 verified3)) (joinVerified (s := 256) (n := 128) (m := 192) (joinVerified (s := 256) (n := 64) (m := 64) verified4 verified5) (joinVerified (s := 384) (n := 64) (m := 128) verified6 (joinVerified (s := 448) (n := 64) (m := 64) verified7 verified8)))) (joinVerified (s := 576) (n := 256) (m := 320) (joinVerified (s := 576) (n := 128) (m := 128) (joinVerified (s := 576) (n := 64) (m := 64) verified9 verified10) (joinVerified (s := 704) (n := 64) (m := 64) verified11 verified12)) (joinVerified (s := 832) (n := 128) (m := 192) (joinVerified (s := 832) (n := 64) (m := 64) verified13 verified14) (joinVerified (s := 960) (n := 64) (m := 128) verified15 (joinVerified (s := 1024) (n := 64) (m := 64) verified16 verified17))))) (joinVerified (s := 1152) (n := 576) (m := 640) (joinVerified (s := 1152) (n := 256) (m := 320) (joinVerified (s := 1152) (n := 128) (m := 128) (joinVerified (s := 1152) (n := 64) (m := 64) verified18 verified19) (joinVerified (s := 1280) (n := 64) (m := 64) verified20 verified21)) (joinVerified (s := 1408) (n := 128) (m := 192) (joinVerified (s := 1408) (n := 64) (m := 64) verified22 verified23) (joinVerified (s := 1536) (n := 64) (m := 128) verified24 (joinVerified (s := 1600) (n := 64) (m := 64) verified25 verified26)))) (joinVerified (s := 1728) (n := 320) (m := 320) (joinVerified (s := 1728) (n := 128) (m := 192) (joinVerified (s := 1728) (n := 64) (m := 64) verified27 verified28) (joinVerified (s := 1856) (n := 64) (m := 128) verified29 (joinVerified (s := 1920) (n := 64) (m := 64) verified30 verified31))) (joinVerified (s := 2048) (n := 128) (m := 192) (joinVerified (s := 2048) (n := 64) (m := 64) verified32 verified33) (joinVerified (s := 2176) (n := 64) (m := 128) verified34 (joinVerified (s := 2240) (n := 64) (m := 64) verified35 verified36)))))) (joinVerified (s := 2368) (n := 1216) (m := 1216) (joinVerified (s := 2368) (n := 576) (m := 640) (joinVerified (s := 2368) (n := 256) (m := 320) (joinVerified (s := 2368) (n := 128) (m := 128) (joinVerified (s := 2368) (n := 64) (m := 64) verified37 verified38) (joinVerified (s := 2496) (n := 64) (m := 64) verified39 verified40)) (joinVerified (s := 2624) (n := 128) (m := 192) (joinVerified (s := 2624) (n := 64) (m := 64) verified41 verified42) (joinVerified (s := 2752) (n := 64) (m := 128) verified43 (joinVerified (s := 2816) (n := 64) (m := 64) verified44 verified45)))) (joinVerified (s := 2944) (n := 320) (m := 320) (joinVerified (s := 2944) (n := 128) (m := 192) (joinVerified (s := 2944) (n := 64) (m := 64) verified46 verified47) (joinVerified (s := 3072) (n := 64) (m := 128) verified48 (joinVerified (s := 3136) (n := 64) (m := 64) verified49 verified50))) (joinVerified (s := 3264) (n := 128) (m := 192) (joinVerified (s := 3264) (n := 64) (m := 64) verified51 verified52) (joinVerified (s := 3392) (n := 64) (m := 128) verified53 (joinVerified (s := 3456) (n := 64) (m := 64) verified54 verified55))))) (joinVerified (s := 3584) (n := 576) (m := 640) (joinVerified (s := 3584) (n := 256) (m := 320) (joinVerified (s := 3584) (n := 128) (m := 128) (joinVerified (s := 3584) (n := 64) (m := 64) verified56 verified57) (joinVerified (s := 3712) (n := 64) (m := 64) verified58 verified59)) (joinVerified (s := 3840) (n := 128) (m := 192) (joinVerified (s := 3840) (n := 64) (m := 64) verified60 verified61) (joinVerified (s := 3968) (n := 64) (m := 128) verified62 (joinVerified (s := 4032) (n := 64) (m := 64) verified63 verified64)))) (joinVerified (s := 4160) (n := 320) (m := 320) (joinVerified (s := 4160) (n := 128) (m := 192) (joinVerified (s := 4160) (n := 64) (m := 64) verified65 verified66) (joinVerified (s := 4288) (n := 64) (m := 128) verified67 (joinVerified (s := 4352) (n := 64) (m := 64) verified68 verified69))) (joinVerified (s := 4480) (n := 128) (m := 192) (joinVerified (s := 4480) (n := 64) (m := 64) verified70 verified71) (joinVerified (s := 4608) (n := 64) (m := 128) verified72 (joinVerified (s := 4672) (n := 64) (m := 64) verified73 verified74))))))) (joinVerified (s := 4800) (n := 2368) (m := 2429) (joinVerified (s := 4800) (n := 1152) (m := 1216) (joinVerified (s := 4800) (n := 576) (m := 576) (joinVerified (s := 4800) (n := 256) (m := 320) (joinVerified (s := 4800) (n := 128) (m := 128) (joinVerified (s := 4800) (n := 64) (m := 64) verified75 verified76) (joinVerified (s := 4928) (n := 64) (m := 64) verified77 verified78)) (joinVerified (s := 5056) (n := 128) (m := 192) (joinVerified (s := 5056) (n := 64) (m := 64) verified79 verified80) (joinVerified (s := 5184) (n := 64) (m := 128) verified81 (joinVerified (s := 5248) (n := 64) (m := 64) verified82 verified83)))) (joinVerified (s := 5376) (n := 256) (m := 320) (joinVerified (s := 5376) (n := 128) (m := 128) (joinVerified (s := 5376) (n := 64) (m := 64) verified84 verified85) (joinVerified (s := 5504) (n := 64) (m := 64) verified86 verified87)) (joinVerified (s := 5632) (n := 128) (m := 192) (joinVerified (s := 5632) (n := 64) (m := 64) verified88 verified89) (joinVerified (s := 5760) (n := 64) (m := 128) verified90 (joinVerified (s := 5824) (n := 64) (m := 64) verified91 verified92))))) (joinVerified (s := 5952) (n := 576) (m := 640) (joinVerified (s := 5952) (n := 256) (m := 320) (joinVerified (s := 5952) (n := 128) (m := 128) (joinVerified (s := 5952) (n := 64) (m := 64) verified93 verified94) (joinVerified (s := 6080) (n := 64) (m := 64) verified95 verified96)) (joinVerified (s := 6208) (n := 128) (m := 192) (joinVerified (s := 6208) (n := 64) (m := 64) verified97 verified98) (joinVerified (s := 6336) (n := 64) (m := 128) verified99 (joinVerified (s := 6400) (n := 64) (m := 64) verified100 verified101)))) (joinVerified (s := 6528) (n := 320) (m := 320) (joinVerified (s := 6528) (n := 128) (m := 192) (joinVerified (s := 6528) (n := 64) (m := 64) verified102 verified103) (joinVerified (s := 6656) (n := 64) (m := 128) verified104 (joinVerified (s := 6720) (n := 64) (m := 64) verified105 verified106))) (joinVerified (s := 6848) (n := 128) (m := 192) (joinVerified (s := 6848) (n := 64) (m := 64) verified107 verified108) (joinVerified (s := 6976) (n := 64) (m := 128) verified109 (joinVerified (s := 7040) (n := 64) (m := 64) verified110 verified111)))))) (joinVerified (s := 7168) (n := 1216) (m := 1213) (joinVerified (s := 7168) (n := 576) (m := 640) (joinVerified (s := 7168) (n := 256) (m := 320) (joinVerified (s := 7168) (n := 128) (m := 128) (joinVerified (s := 7168) (n := 64) (m := 64) verified112 verified113) (joinVerified (s := 7296) (n := 64) (m := 64) verified114 verified115)) (joinVerified (s := 7424) (n := 128) (m := 192) (joinVerified (s := 7424) (n := 64) (m := 64) verified116 verified117) (joinVerified (s := 7552) (n := 64) (m := 128) verified118 (joinVerified (s := 7616) (n := 64) (m := 64) verified119 verified120)))) (joinVerified (s := 7744) (n := 320) (m := 320) (joinVerified (s := 7744) (n := 128) (m := 192) (joinVerified (s := 7744) (n := 64) (m := 64) verified121 verified122) (joinVerified (s := 7872) (n := 64) (m := 128) verified123 (joinVerified (s := 7936) (n := 64) (m := 64) verified124 verified125))) (joinVerified (s := 8064) (n := 128) (m := 192) (joinVerified (s := 8064) (n := 64) (m := 64) verified126 verified127) (joinVerified (s := 8192) (n := 64) (m := 128) verified128 (joinVerified (s := 8256) (n := 64) (m := 64) verified129 verified130))))) (joinVerified (s := 8384) (n := 576) (m := 637) (joinVerified (s := 8384) (n := 256) (m := 320) (joinVerified (s := 8384) (n := 128) (m := 128) (joinVerified (s := 8384) (n := 64) (m := 64) verified131 verified132) (joinVerified (s := 8512) (n := 64) (m := 64) verified133 verified134)) (joinVerified (s := 8640) (n := 128) (m := 192) (joinVerified (s := 8640) (n := 64) (m := 64) verified135 verified136) (joinVerified (s := 8768) (n := 64) (m := 128) verified137 (joinVerified (s := 8832) (n := 64) (m := 64) verified138 verified139)))) (joinVerified (s := 8960) (n := 320) (m := 317) (joinVerified (s := 8960) (n := 128) (m := 192) (joinVerified (s := 8960) (n := 64) (m := 64) verified140 verified141) (joinVerified (s := 9088) (n := 64) (m := 128) verified142 (joinVerified (s := 9152) (n := 64) (m := 64) verified143 verified144))) (joinVerified (s := 9280) (n := 128) (m := 189) (joinVerified (s := 9280) (n := 64) (m := 64) verified145 verified146) (joinVerified (s := 9408) (n := 64) (m := 125) verified147 (joinVerified (s := 9472) (n := 64) (m := 61) verified148 verified149))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem checked_plane (k : ℕ) (hk : k < 9597) : planeCheck k = true := by
  have hv : (List.range 9597).all (fun j => planeCheck (0+j)) = true := allVerified
  simpa using List.all_eq_true.mp hv k (List.mem_range.mpr hk)

end HammingMask

namespace HammingMask

open HammingNormalization

theorem colCodes_length : colCodes.length = 9597 := by
  simpa only [List.length_map, List.length_range] using congrArg List.length HammingOrbit.sourceList

private theorem get_source (k : Fin colCodes.length) :
    colCodes[k.val] = HammingRank.unrank k.val := by
  have hk : k.val < 9597 := colCodes_length ▸ k.isLt
  have h := congrArg (fun l : List ℕ => l[k.val]?) HammingOrbit.sourceList
  simpa only [List.getElem?_eq_getElem k.isLt, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.some.injEq] using h

theorem compactPlanes_spec (k : Fin colCodes.length) (r : Fin 9) (b : Fin 3) :
    (compactPlanes r b).testBit k.val = (decode colCodes[k.val] r).val.testBit b.val := by
  have hk : k.val < 9597 := colCodes_length ▸ k.isLt
  have allrows := checked_plane k.val hk
  have onerow := List.all_eq_true.mp allrows r.val (List.mem_range.mpr r.isLt)
  have onebit := List.all_eq_true.mp onerow b.val (List.mem_range.mpr b.isLt)
  rw [get_source k]
  unfold compactPlanes decode
  have pow3 : (2 : ℕ) ^ 3 = 8 := by decide
  simpa only [beq_iff_eq, Nat.shiftRight_eq_div_pow, pow_mul, pow3, Fin.val_ofNat] using onebit

end HammingMask

namespace HammingReflect

def allColumns : Nat := 2 ^ 9597 - 1

def singleCode (keys weight present : Nat → Nat) (target : Int) (code : Nat) : Nat :=
  let i := code % 36
  let j := code / 36 % 36
  let t := code / 1296
  let u := (t-1) % 512
  let v := (t-1) / 512
  let a : Int := keys i
  let b : Int := keys j
  if t = 0 then
    if i ≠ j ∧ a - b = target then allColumns else 0
  else if v < 512 ∧ u ≠ v ∧
        a + (weight u : Int) - (b + (weight v : Int)) = target then
    present u &&& present v
  else 0

def edgeIndex (i j : Nat) : Nat := 10 + i*(17-i)/2 + (j-i-1)

def queries : Array Int :=
  #[0, 1,5,25,125,625,3125,15625,78125,390625] ++
  ((List.range 9).flatMap fun i => ((List.range 9).filter (i < ·)).map
    fun j => (5^i : Int) - 5^j).toArray

def checkOutcome (b : Array Nat) : Bool :=
  let bad := b.getD 0 0
  (List.range 9).all (fun i => (bad ||| b.getD (i+1) 0) == allColumns) &&
  (List.range 9).all (fun i => (List.range 9).all fun j => (List.range 9).all fun k =>
    (decide (i ≥ j) || decide (j ≥ k)) ||
    (bad ||| b.getD (edgeIndex i j) 0 ||| b.getD (edgeIndex i k) 0 |||
      b.getD (edgeIndex j k) 0) == allColumns)

end HammingReflect
namespace HammingCompact

/-- The low tag chooses a frequent gap, a less frequent gap, or a literal. -/
def nextGap (table stream : Nat) : Nat × Nat :=
  let t := stream % 16
  if t < 14 then ((table >>> (11*t)) % 2048, stream >>> 4)
  else if t = 14 then
    ((table >>> (11*(14 + ((stream >>> 4) % 64)))) % 2048, stream >>> 10)
  else ((stream >>> 4) % 2048, stream >>> 15)

/-- Recover a full witness code from the two ordered prefix-word indices.
The final checker validates the restored code against its exact score. -/
def restore (table : Nat) (key : Nat → Nat) (target : Int) (ij : Nat) : Nat :=
  let d := target - (key (ij % 36) : Int) + (key (ij / 36) : Int)
  if d = 0 then ij else
    let w := (d + 488281).toNat
    let block := fun t => (table >>> (12*t)) % 4096
    let tag := 1 + block (w % 125) + 8*block (w / 125 % 125) + 64*block (w / 15625)
    ij + 1296*tag

/-- Each iteration verifies one decoded witness, then unions the columns
that it covers. Fuel bounds the checker even on malformed encodings. -/
def gapUnion (table : Nat) (fn : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, stream, next =>
    if stream ≤ 1 then 0 else
      let g := nextGap table stream
      let ij := next + g.1
      fn ij ||| gapUnion table fn fuel g.2 (ij+1)

theorem witness_of_gapUnion (table : Nat) (fn : Nat → Nat) (fuel stream next col : Nat)
    (h : (gapUnion table fn fuel stream next).testBit col = true) :
    ∃ ij, (fn ij).testBit col = true := by
  induction fuel generalizing stream next with
  | zero => simp [gapUnion] at h
  | succ n ih =>
    by_cases hs : stream ≤ 1
    · simp [gapUnion, hs] at h
    · simp only [gapUnion, if_neg hs, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨_, h⟩
      · exact ih _ _ h

end HammingCompact

namespace HammingReflect
def weighted : Nat := 0xee6b3dcd63b9aa77353ee681dccffb99df733aee5b9dcb6fb96bf72d6ee587dcb0bb95f772bdee1d1dc39fb871f70e2ee19fdc33bb865770c9ee0d7dc1abb83377065ee0a5dc147b826f704cece49d9c8fb38ff671eece17d9c2bb38376705ecd4fd9a9bb351766a1ecd1dd9a37b344f6688ec967d92cbb257764adec935d9267b24af6494ec86dd90d7b218f6430ec83bd9073b20c76417e6ca1cd93f9b25f364ae6c6fcd8db9b1973631e6ba7cd74b9ae7735cde6b75cd6e79adaf35b4e67bfccf7b99ed733d9e678dccf1799e0f33c0e66c5ccd8799aef335ce6693ccd2399a273343e5437ca86b950b72a15e5405ca80794fef29fce533dca67794ccf2998e530bca61394c07297fe4f55c9ea793d2f27a4e4f23c9e4393c67278be4e5bc9cb3939472727e4e29c9c4f9387f270ec8459908af2113e4226c84279084b21076420dc835f906bb20d5641a9c832d9065720c8e4190c7f778feeb1fdb63fb5c7f458fe871fcee3f9cc7e7d8fcf71f9ce3f38c7e4b8fc931f9063f1fc6bef8d7db1af9635f1c6bbd8d7771aece35d8c6af58d5e71abae3574c6ac38d5831aae6355bc670d8ce1719c0e3380c66db8cdb319b463367c66138cc23198263303c65e18cbbf1975e32eac0a478148b028f6051dc0a15814270282e0504c094d812970250e04a0c091b81233024460487c056580ac70156e02acc053380a63014a60293c046b808d301186022fc04398086f010be0216bf1dd7e3b6fc74df8e8bf1ab7e352fc685f8cfbf0e37e1c2fc365f86bbf0b17e15efc29df852becfb7d9f2fb3c5f677becc97d98efb2fdf65ebec017d7fefafddf5fabebcf7d79afaf15f5e12faf05f5dcbeb997d722fabe5f578bead17d592f9f65f3e8be7b17cf52f9c45f384be6e97cdc2f60e5ec18bd8117b012f5dc5ebb4bd7497ae82f5145ea24bd4297a842f4e25e9c0bd3617a6b2e2865c508b89f1713d2e2545c4a4b892971242e18c5c314b860970c02e15a5c2b0b854170a72dda45bb44b76696ecc2dd725bae0b75a16eb32dcaa5b950b72816e4f2dc785b8ecb71b96e36280de501b8a03514069280ac50154a0289405027fe44ffc49ff693fec27fb24ff609fea13fd327bfc4f7f49efc93df827bca4f7909ef013ddf27b024f6009ebe13d7b27ad04f59c9eb193d62268744d0e49a1a93434268424d0809a0e1341b2677a4cef099dc133b7267484ce8c99cf9339e263924c72098e2131c3263604c6bc98d5931aa262984c52c98a393146262664c4c898971312d0989613128262304c4509864130c4261684c2c0979c12f3425e484bc80976a12ed025d804baf093b41276424ea849d4093821270024de049bb092ba1257024ac04957092881250c249f8493e0802c1005420088401007ffa0fff01ffc03ff707f320fe601fca03f9307f000fdfc1fbd83f7a07b4a0f6901ed003d9f07b180f62c1ec383d8607a500f49c1e9183d2207a1e0f4381e8503d0901e8403d04079e80f3c01e5203ca0079200f2301d8a03b10076000ebf01d5803aac075380ea6019a203340066600ccb01970032dc065980cb2018a80314c062780c4e01876030e8061b00c350061a00c30018400307005e800bcc0177802ee0052000a3c01458028a004ee009d8013900271001380026c004b800960010600208003f0007d0003e00078000d000190000c00014000080000

def keyAt (a b i : Nat) : Nat :=
  ((a >>> (19*(i/6))) % 524288) + ((b >>> (19*(i%6))) % 524288)
def weightAt (m : Nat) : Nat := (weighted >>> (19*m)) % 524288
def checkedAnswer (gap chunk : Nat) (keys weight present : Nat → Nat) (cert : Array Nat) : Array Nat :=
  (Array.range 46).map fun j =>
    let t := queries.getD j 0
    HammingCompact.gapUnion gap (fun ij =>
      singleCode keys weight present t (HammingCompact.restore chunk keys t ij))
      240 (cert.getD j 0) 0

end HammingReflect
namespace HammingPalettes

abbrev Col := Fin 9 → Fin 6
def decode (code : ℕ) : Col := fun r => Fin.ofNat 6 (code / 8^r.val % 8)

def colorWeight (code : ℕ) (c : Fin 6) : ℕ :=
  ∑ r : Fin 9, if decode code r = c then 5^r.val else 0

def packSix (a : Fin 6 → ℕ) : ℕ :=
  a 0 + 524288 * (a 1 + 524288 * (a 2 + 524288 * (a 3 + 524288 * (a 4 + 524288*a 5))))

theorem colorWeight_lt (code : ℕ) (c : Fin 6) : colorWeight code c < 524288 := by
  have bound : colorWeight code c ≤ ∑ r : Fin 9, 5^r.val := by
    apply Finset.sum_le_sum
    intro r _
    split <;> simp
  have h : (∑ r : Fin 9, 5^r.val : ℕ) = 488281 := by decide +kernel
  omega

theorem field_get {a : Fin 6 → ℕ} (h : ∀ c, a c < 524288) (c : Fin 6) :
    ((packSix a >>> (19*c.val)) % 524288) = a c := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  fin_cases c
  · change ((packSix a >>> (19*0)) % 524288) = a 0
    norm_num [packSix, Nat.shiftRight_eq_div_pow]
    omega
  · change ((packSix a >>> (19*1)) % 524288) = a 1
    norm_num [packSix, Nat.shiftRight_eq_div_pow]
    omega
  · change ((packSix a >>> (19*2)) % 524288) = a 2
    norm_num [packSix, Nat.shiftRight_eq_div_pow]
    omega
  · change ((packSix a >>> (19*3)) % 524288) = a 3
    norm_num [packSix, Nat.shiftRight_eq_div_pow]
    omega
  · change ((packSix a >>> (19*4)) % 524288) = a 4
    norm_num [packSix, Nat.shiftRight_eq_div_pow]
    omega
  · change ((packSix a >>> (19*5)) % 524288) = a 5
    norm_num [packSix, Nat.shiftRight_eq_div_pow]
    omega

def palette (code : ℕ) := packSix (colorWeight code)

end HammingPalettes

namespace HammingInterpret
open HammingExtension

def columnWeight (col : Row → Color) (a : Color) : ℕ :=
  ∑ r : Row, if col r = a then 5^r.val else 0

theorem key_sum (rows : Row → TripleWord) (x : TripleWord) :
    key rows x = ∑ j : Fin 3, columnWeight (fun r => rows r j) (x j) := by
  simp only [key, encode, natHits, Finset.sum_mul, columnWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

def firstChar (i : Fin 36) : Color := ⟨i.val / 6, by omega⟩
def secondChar (i : Fin 36) : Color := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩
def makeWord (i : Fin 36) (a : Color) : TripleWord := ![firstChar i, secondChar i, a]

theorem different_words {i j : Fin 36} {a b : Color} (h : i ≠ j ∨ a ≠ b) :
    makeWord i a ≠ makeWord j b := by
  intro e
  rcases h with h | h
  · apply h
    apply Fin.ext
    have e0 := congrArg Fin.val (congrFun e (0 : Fin 3))
    have e1 := congrArg Fin.val (congrFun e (1 : Fin 3))
    change i.val / 6 = j.val / 6 at e0
    change i.val % 6 = j.val % 6 at e1
    omega
  · exact h (congrFun e (2 : Fin 3))

theorem key_word (rows : Row → TripleWord) (i : Fin 36) (a : Color) :
    key rows (makeWord i a) =
      columnWeight (fun r => rows r 0) (firstChar i) +
      columnWeight (fun r => rows r 1) (secondChar i) +
      columnWeight (fun r => rows r 2) a := by
  rw [key_sum, Fin.sum_univ_three]
  rfl

theorem keyWitness_of_scores (rows : Row → TripleWord) {target : ℤ}
    (first : Fin 36 → ℕ) (third : Color → ℕ)
    (hfirst : ∀ i, first i =
      columnWeight (fun r => rows r 0) (firstChar i) +
      columnWeight (fun r => rows r 1) (secondChar i))
    (hthird : ∀ a, third a = columnWeight (fun r => rows r 2) a)
    (h : ∃ i j : Fin 36, ∃ a b : Color, (i ≠ j ∨ a ≠ b) ∧
      (first i : ℤ) + third a - ((first j : ℤ) + third b) = target) :
    keyWitness rows target := by
  obtain ⟨i,j,a,b,hd,hv⟩ := h
  refine ⟨makeWord i a, makeWord j b, different_words hd, ?_⟩
  simpa only [key_word, hfirst, hthird, Nat.cast_add] using hv

def weightOf (m : ℕ) : ℕ := ∑ r : Row, if m.testBit r.val then 5^r.val else 0

theorem weight_of_mask {m : Nat} {col : Row → Color} {a : Color}
    (h : ∀ r : Row, m.testBit r.val = decide (col r = a)) :
    weightOf m = columnWeight col a := by simp [weightOf, columnWeight, h]

end HammingInterpret

namespace HammingReflect

theorem bitFromCompact {gap chunk : Nat} {keys weight present : Nat → Nat}
    {cert : Array Nat} {j col : Nat} (hj : j < 46)
    (h : ((checkedAnswer gap chunk keys weight present cert).getD j 0).testBit col = true) :
    ∃ code, (singleCode keys weight present (queries.getD j 0) code).testBit col = true := by
  have h' : (HammingCompact.gapUnion gap (fun ij =>
      singleCode keys weight present (queries.getD j 0)
        (HammingCompact.restore chunk keys (queries.getD j 0) ij))
      240 (cert.getD j 0) 0).testBit col = true := by
    simpa [checkedAnswer, Array.getD_eq_getD_getElem?, Array.getElem?_range, hj] using h
  obtain ⟨ij,hi⟩ := HammingCompact.witness_of_gapUnion _ _ _ _ _ _ h'
  exact ⟨_, hi⟩


theorem bits_of_outcome {b : Array Nat} (ok : checkOutcome b = true) {col : Nat}
    (hcol : col < 9597) :
    (b.getD 0 0).testBit col = true ∨
      (∀ i : Fin 9, (b.getD (i.val + 1) 0).testBit col = true) ∧
      ∀ i j k : Fin 9, i < j → j < k →
        (b.getD (edgeIndex i j) 0).testBit col = true ∨
        (b.getD (edgeIndex i k) 0).testBit col = true ∨
        (b.getD (edgeIndex j k) 0).testBit col = true := by
  have ha : allColumns.testBit col = true := by
    simp only [allColumns, Nat.testBit_two_pow_sub_one, decide_eq_true hcol]
  simp only [checkOutcome, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  by_cases hb : (b.getD 0 0).testBit col = true
  · exact Or.inl hb
  right
  have hb' : (b.getD 0 0).testBit col = false := by simpa using hb
  constructor
  · intro i
    have h := eq_of_beq (ok.1 i.val i.isLt)
    have ht := congrArg (fun n : Nat => n.testBit col) h
    simpa only [Nat.testBit_or, ha, hb', Bool.false_or] using ht
  · intro i j k hij hjk
    have h := ok.2 i.val i.isLt j.val j.isLt k.val k.isLt
    have hij' : ¬ i.val ≥ j.val := Nat.not_le.mpr hij
    have hjk' : ¬ j.val ≥ k.val := Nat.not_le.mpr hjk
    simp only [decide_eq_false hij', decide_eq_false hjk', Bool.false_or] at h
    have ht := congrArg (fun n : Nat => n.testBit col) (eq_of_beq h)
    simpa only [Nat.testBit_or, ha, hb', Bool.false_or, Bool.or_eq_true, or_assoc] using ht

theorem zero_query : queries.getD 0 0 = 0 := by decide +kernel
theorem unit_queries : ∀ i : Fin 9, queries.getD (i.val+1) 0 = (5 : Int)^i.val := by decide +kernel
theorem pair_queries : ∀ i j : Fin 9, i < j →
    queries.getD (edgeIndex i j) 0 = (5 : Int)^i.val - (5 : Int)^j.val := by decide +kernel
theorem edgeIndex_lt : ∀ i j : Fin 9, i < j → edgeIndex i j < 46 := by decide +kernel

def witnessed (keys weight present : Nat → Nat) (col : Nat) (target : Int) : Prop :=
  ∃ code, (singleCode keys weight present target code).testBit col = true

theorem certified_cases {keys weight present : Nat → Nat} {cert : Array Nat} {gap chunk : Nat} {col : Nat} (hcol : col < 9597)
    (ok : checkOutcome (checkedAnswer gap chunk keys weight present cert) = true) :
    witnessed keys weight present col 0 ∨
      (∀ i : Fin 9, witnessed keys weight present col (5^i.val)) ∧
        ∀ i j k : Fin 9, i < j → j < k →
          witnessed keys weight present col (5^i.val - 5^j.val) ∨
          witnessed keys weight present col (5^i.val - 5^k.val) ∨
          witnessed keys weight present col (5^j.val - 5^k.val) := by
  let b := checkedAnswer gap chunk keys weight present cert
  have edge {p q : Fin 9} (hpq : p < q) (ht : (b.getD (edgeIndex p q) 0).testBit col = true) :
      witnessed keys weight present col (5^p.val - 5^q.val) := by
    simpa only [witnessed, pair_queries p q hpq] using bitFromCompact (edgeIndex_lt p q hpq) ht
  obtain hz | ⟨hu, hp⟩ := bits_of_outcome ok hcol
  · left
    simpa only [witnessed, zero_query] using bitFromCompact (j := 0) (by decide) hz
  right
  constructor
  · intro i
    have hlt : i.val + 1 < 46 := by omega
    simpa only [witnessed, unit_queries i] using bitFromCompact hlt (hu i)
  · intro i j k hij hjk
    exact (hp i j k hij hjk).imp (edge hij) (Or.imp (edge (lt_trans hij hjk)) (edge hjk))

end HammingReflect

namespace HammingReflect

theorem score_of_witness {keys weight present : Nat → Nat}
    {mask : Fin 6 → Nat} {target : Int} {col code : Nat}
    (hmem : ∀ m < 512, (present m).testBit col = true → ∃ a, mask a = m)
    (h : (singleCode keys weight present target code).testBit col = true) :
    ∃ i j : Fin 36, ∃ a b : Fin 6, (i ≠ j ∨ a ≠ b) ∧
      (keys i.val : Int) + weight (mask a) -
        ((keys j.val : Int) + weight (mask b)) = target := by
  let i : Fin 36 := ⟨code % 36, Nat.mod_lt _ (by decide)⟩
  let j : Fin 36 := ⟨code / 36 % 36, Nat.mod_lt _ (by decide)⟩
  let t := code / 1296
  let u := (t-1) % 512
  let v := (t-1) / 512
  let x : Int := keys i.val
  let y : Int := keys j.val
  change (if t = 0 then
    if i.val ≠ j.val ∧ x - y = target then allColumns else 0
    else if v < 512 ∧ u ≠ v ∧ x + (weight u : Int) -
      (y + (weight v : Int)) = target then present u &&& present v else 0).testBit col = true at h
  split at h
  · split at h
    next hsame =>
      refine ⟨i, j, 0, 0, Or.inl (fun e => hsame.1 (congrArg Fin.val e)), ?_⟩
      change x + _ - (y + _) = target
      linarith [hsame.2]
    next => simp at h
  · split at h
    next hd =>
      obtain ⟨hv, huv, heq⟩ := hd
      have hb := h
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      obtain ⟨a, ha⟩ := hmem u (Nat.mod_lt _ (by decide)) hb.1
      obtain ⟨b, hb'⟩ := hmem v hv hb.2
      refine ⟨i, j, a, b, Or.inr (fun e => huv (ha.symm.trans ((congrArg mask e).trans hb'))), ?_⟩
      simpa only [ha, hb'] using heq
    next => simp at h

end HammingReflect

namespace HammingReflect
open HammingExtension HammingInterpret

theorem weightAt_correct : ∀ m : Fin 512, weightAt m = weightOf m := by decide +kernel

/-- A successful closed check proves the full census criterion for these three columns. -/
theorem concrete_census {gap chunk col : Nat} {keys present : Nat → Nat} {cert : Array Nat}
    (hcol : col < 9597) (rows : Row → TripleWord) (mask : Color → ℕ)
    (hkeys : ∀ i : Fin 36, keys i.val =
      columnWeight (fun r => rows r 0) (firstChar i) + columnWeight (fun r => rows r 1) (secondChar i))
    (hmask : ∀ a, mask a < 512)
    (hdigit : ∀ a (r : Row), (mask a).testBit r.val = decide (rows r 2 = a))
    (hmem : ∀ m < 512, (present m).testBit col = true → ∃ a, mask a = m)
    (ok : checkOutcome (checkedAnswer gap chunk keys weightAt present cert) = true)
    (inj : Function.Injective (hits rows)) :
    (∀ i, realizes rows (fun r => hit r i)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → edge rows i j ∨ edge rows i k ∨ edge rows j k := by
  apply criteria_of_key_witnesses (W := witnessed keys weightAt present col) _ inj (certified_cases hcol ok)
  intro t h
  obtain ⟨code,hc⟩ := h
  have weights (a : Color) : weightAt (mask a) = columnWeight (fun r => rows r 2) a :=
    (weightAt_correct ⟨mask a, hmask a⟩).trans (weight_of_mask (hdigit a))
  exact keyWitness_of_scores rows (fun i => keys i.val) (fun a => weightAt (mask a))
    hkeys weights (score_of_witness hmem hc)

end HammingReflect


namespace HammingReflect

abbrev testPlanes := HammingMask.compactPlanes
def lane0 : Nat := ((allColumns ^^^ (testPlanes 0 0)) &&& (allColumns ^^^ (testPlanes 0 1)) &&& (allColumns ^^^ (testPlanes 0 2))) ||| (((testPlanes 0 0) &&& (allColumns ^^^ (testPlanes 0 1)) &&& (allColumns ^^^ (testPlanes 0 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 0 0)) &&& (testPlanes 0 1) &&& (allColumns ^^^ (testPlanes 0 2))) <<< 19194) ||| (((testPlanes 0 0) &&& (testPlanes 0 1) &&& (allColumns ^^^ (testPlanes 0 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 0 0)) &&& (allColumns ^^^ (testPlanes 0 1)) &&& (testPlanes 0 2)) <<< 38388) ||| (((testPlanes 0 0) &&& (allColumns ^^^ (testPlanes 0 1)) &&& (testPlanes 0 2)) <<< 47985)
def lane1 : Nat := ((allColumns ^^^ (testPlanes 1 0)) &&& (allColumns ^^^ (testPlanes 1 1)) &&& (allColumns ^^^ (testPlanes 1 2))) ||| (((testPlanes 1 0) &&& (allColumns ^^^ (testPlanes 1 1)) &&& (allColumns ^^^ (testPlanes 1 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 1 0)) &&& (testPlanes 1 1) &&& (allColumns ^^^ (testPlanes 1 2))) <<< 19194) ||| (((testPlanes 1 0) &&& (testPlanes 1 1) &&& (allColumns ^^^ (testPlanes 1 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 1 0)) &&& (allColumns ^^^ (testPlanes 1 1)) &&& (testPlanes 1 2)) <<< 38388) ||| (((testPlanes 1 0) &&& (allColumns ^^^ (testPlanes 1 1)) &&& (testPlanes 1 2)) <<< 47985)
def lane2 : Nat := ((allColumns ^^^ (testPlanes 2 0)) &&& (allColumns ^^^ (testPlanes 2 1)) &&& (allColumns ^^^ (testPlanes 2 2))) ||| (((testPlanes 2 0) &&& (allColumns ^^^ (testPlanes 2 1)) &&& (allColumns ^^^ (testPlanes 2 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 2 0)) &&& (testPlanes 2 1) &&& (allColumns ^^^ (testPlanes 2 2))) <<< 19194) ||| (((testPlanes 2 0) &&& (testPlanes 2 1) &&& (allColumns ^^^ (testPlanes 2 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 2 0)) &&& (allColumns ^^^ (testPlanes 2 1)) &&& (testPlanes 2 2)) <<< 38388) ||| (((testPlanes 2 0) &&& (allColumns ^^^ (testPlanes 2 1)) &&& (testPlanes 2 2)) <<< 47985)
def lane3 : Nat := ((allColumns ^^^ (testPlanes 3 0)) &&& (allColumns ^^^ (testPlanes 3 1)) &&& (allColumns ^^^ (testPlanes 3 2))) ||| (((testPlanes 3 0) &&& (allColumns ^^^ (testPlanes 3 1)) &&& (allColumns ^^^ (testPlanes 3 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 3 0)) &&& (testPlanes 3 1) &&& (allColumns ^^^ (testPlanes 3 2))) <<< 19194) ||| (((testPlanes 3 0) &&& (testPlanes 3 1) &&& (allColumns ^^^ (testPlanes 3 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 3 0)) &&& (allColumns ^^^ (testPlanes 3 1)) &&& (testPlanes 3 2)) <<< 38388) ||| (((testPlanes 3 0) &&& (allColumns ^^^ (testPlanes 3 1)) &&& (testPlanes 3 2)) <<< 47985)
def lane4 : Nat := ((allColumns ^^^ (testPlanes 4 0)) &&& (allColumns ^^^ (testPlanes 4 1)) &&& (allColumns ^^^ (testPlanes 4 2))) ||| (((testPlanes 4 0) &&& (allColumns ^^^ (testPlanes 4 1)) &&& (allColumns ^^^ (testPlanes 4 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 4 0)) &&& (testPlanes 4 1) &&& (allColumns ^^^ (testPlanes 4 2))) <<< 19194) ||| (((testPlanes 4 0) &&& (testPlanes 4 1) &&& (allColumns ^^^ (testPlanes 4 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 4 0)) &&& (allColumns ^^^ (testPlanes 4 1)) &&& (testPlanes 4 2)) <<< 38388) ||| (((testPlanes 4 0) &&& (allColumns ^^^ (testPlanes 4 1)) &&& (testPlanes 4 2)) <<< 47985)
def lane5 : Nat := ((allColumns ^^^ (testPlanes 5 0)) &&& (allColumns ^^^ (testPlanes 5 1)) &&& (allColumns ^^^ (testPlanes 5 2))) ||| (((testPlanes 5 0) &&& (allColumns ^^^ (testPlanes 5 1)) &&& (allColumns ^^^ (testPlanes 5 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 5 0)) &&& (testPlanes 5 1) &&& (allColumns ^^^ (testPlanes 5 2))) <<< 19194) ||| (((testPlanes 5 0) &&& (testPlanes 5 1) &&& (allColumns ^^^ (testPlanes 5 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 5 0)) &&& (allColumns ^^^ (testPlanes 5 1)) &&& (testPlanes 5 2)) <<< 38388) ||| (((testPlanes 5 0) &&& (allColumns ^^^ (testPlanes 5 1)) &&& (testPlanes 5 2)) <<< 47985)
def lane6 : Nat := ((allColumns ^^^ (testPlanes 6 0)) &&& (allColumns ^^^ (testPlanes 6 1)) &&& (allColumns ^^^ (testPlanes 6 2))) ||| (((testPlanes 6 0) &&& (allColumns ^^^ (testPlanes 6 1)) &&& (allColumns ^^^ (testPlanes 6 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 6 0)) &&& (testPlanes 6 1) &&& (allColumns ^^^ (testPlanes 6 2))) <<< 19194) ||| (((testPlanes 6 0) &&& (testPlanes 6 1) &&& (allColumns ^^^ (testPlanes 6 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 6 0)) &&& (allColumns ^^^ (testPlanes 6 1)) &&& (testPlanes 6 2)) <<< 38388) ||| (((testPlanes 6 0) &&& (allColumns ^^^ (testPlanes 6 1)) &&& (testPlanes 6 2)) <<< 47985)
def lane7 : Nat := ((allColumns ^^^ (testPlanes 7 0)) &&& (allColumns ^^^ (testPlanes 7 1)) &&& (allColumns ^^^ (testPlanes 7 2))) ||| (((testPlanes 7 0) &&& (allColumns ^^^ (testPlanes 7 1)) &&& (allColumns ^^^ (testPlanes 7 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 7 0)) &&& (testPlanes 7 1) &&& (allColumns ^^^ (testPlanes 7 2))) <<< 19194) ||| (((testPlanes 7 0) &&& (testPlanes 7 1) &&& (allColumns ^^^ (testPlanes 7 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 7 0)) &&& (allColumns ^^^ (testPlanes 7 1)) &&& (testPlanes 7 2)) <<< 38388) ||| (((testPlanes 7 0) &&& (allColumns ^^^ (testPlanes 7 1)) &&& (testPlanes 7 2)) <<< 47985)
def lane8 : Nat := ((allColumns ^^^ (testPlanes 8 0)) &&& (allColumns ^^^ (testPlanes 8 1)) &&& (allColumns ^^^ (testPlanes 8 2))) ||| (((testPlanes 8 0) &&& (allColumns ^^^ (testPlanes 8 1)) &&& (allColumns ^^^ (testPlanes 8 2))) <<< 9597) ||| (((allColumns ^^^ (testPlanes 8 0)) &&& (testPlanes 8 1) &&& (allColumns ^^^ (testPlanes 8 2))) <<< 19194) ||| (((testPlanes 8 0) &&& (testPlanes 8 1) &&& (allColumns ^^^ (testPlanes 8 2))) <<< 28791) ||| (((allColumns ^^^ (testPlanes 8 0)) &&& (allColumns ^^^ (testPlanes 8 1)) &&& (testPlanes 8 2)) <<< 38388) ||| (((testPlanes 8 0) &&& (allColumns ^^^ (testPlanes 8 1)) &&& (testPlanes 8 2)) <<< 47985)
def universeLanes : Nat := 2^57582 - 1
def rowGroup0 (i : Nat) : Nat := match i with
  | 0 => ((universeLanes ^^^ lane0) &&& (universeLanes ^^^ lane1) &&& (universeLanes ^^^ lane2))
  | 1 => (lane0 &&& (universeLanes ^^^ lane1) &&& (universeLanes ^^^ lane2))
  | 2 => ((universeLanes ^^^ lane0) &&& lane1 &&& (universeLanes ^^^ lane2))
  | 3 => (lane0 &&& lane1 &&& (universeLanes ^^^ lane2))
  | 4 => ((universeLanes ^^^ lane0) &&& (universeLanes ^^^ lane1) &&& lane2)
  | 5 => (lane0 &&& (universeLanes ^^^ lane1) &&& lane2)
  | 6 => ((universeLanes ^^^ lane0) &&& lane1 &&& lane2)
  | 7 => (lane0 &&& lane1 &&& lane2)
  | _ => 0
def rowGroup1 (i : Nat) : Nat := match i with
  | 0 => ((universeLanes ^^^ lane3) &&& (universeLanes ^^^ lane4) &&& (universeLanes ^^^ lane5))
  | 1 => (lane3 &&& (universeLanes ^^^ lane4) &&& (universeLanes ^^^ lane5))
  | 2 => ((universeLanes ^^^ lane3) &&& lane4 &&& (universeLanes ^^^ lane5))
  | 3 => (lane3 &&& lane4 &&& (universeLanes ^^^ lane5))
  | 4 => ((universeLanes ^^^ lane3) &&& (universeLanes ^^^ lane4) &&& lane5)
  | 5 => (lane3 &&& (universeLanes ^^^ lane4) &&& lane5)
  | 6 => ((universeLanes ^^^ lane3) &&& lane4 &&& lane5)
  | 7 => (lane3 &&& lane4 &&& lane5)
  | _ => 0
def rowGroup2 (i : Nat) : Nat := match i with
  | 0 => ((universeLanes ^^^ lane6) &&& (universeLanes ^^^ lane7) &&& (universeLanes ^^^ lane8))
  | 1 => (lane6 &&& (universeLanes ^^^ lane7) &&& (universeLanes ^^^ lane8))
  | 2 => ((universeLanes ^^^ lane6) &&& lane7 &&& (universeLanes ^^^ lane8))
  | 3 => (lane6 &&& lane7 &&& (universeLanes ^^^ lane8))
  | 4 => ((universeLanes ^^^ lane6) &&& (universeLanes ^^^ lane7) &&& lane8)
  | 5 => (lane6 &&& (universeLanes ^^^ lane7) &&& lane8)
  | 6 => ((universeLanes ^^^ lane6) &&& lane7 &&& lane8)
  | 7 => (lane6 &&& lane7 &&& lane8)
  | _ => 0
def allLanesAt (n : Nat) := rowGroup0 (n%8) &&& rowGroup1 (n/8%8) &&& rowGroup2 (n/64%8)
def contractLanes (v : Nat) : Nat := (v ||| (v >>> 9597) ||| (v >>> 19194) ||| (v >>> 28791) ||| (v >>> 38388) ||| (v >>> 47985)) &&& allColumns
def slowMaskColumns (n : Nat) := contractLanes (allLanesAt n)
def maskColumns := slowMaskColumns

def gapTable : Nat := 0x2743684b3a43482a09034a7e8d91acd347f01e98927e7404604e14c22d0b0894341404111e096870260774302682fa060580e0218560d46c018a1206c0a82002807c0901a0181ac07819026024080060100381100a01a01c1484703a35c0b8110160100182300a00800800
def chunkTable : Nat := 0x1000200000000001000200002002003002202000000001000200400400401400600000000001000200000000001000200002002003002202000000001000200400400401400600004004005004204004004005004204006006007006206004004005004204404404405404604000000001000200000000001000200002002003002202000000001000200400400401400600800800801800a00800800801800a00802802803802a02800800801800a00c00c00c01c00e00
def certGroup0 (n : Nat) : Array Nat := match n with
  | 0 => #[0x80009009008040007c0240240208f19aadc6c0dbc00e0101002f84000e201107fe04aa700b036f007800fe007871097fb186f,0x22001f0043fb06b0057e0d729d880b3c1ae53b108679ce9cc44108f,0x22001f0043fb06b0057e0d729d880b3c1ae53b108679ce9cc44108f,0x88007c010fe402e90063e0d727d880cbc1ae4fb10f579ce9cc44030f,0x88007c010fe402e90063e0d727d880cbc1ae4fb10f579ce9cc44030f,0x6ae,0x60e,0xc11f,0xb39f,0x63e,1,0x101043b06e37386e30bde20015fd02bf880057f4109e0c0277c8058307a101f,0x42ae,0x986f,0x986f,0x5b5795cf,0x5b87956f,1,0xa47ff,0x101043b06e37386e30bde20015fd02bf880057f4109e0c0277c8058307a101f,0x8029c887c81f0829c4fc2d7087df23b45ae10fbe4760031f38c09fe671990ef,0x200a7221f07c224707770b5c2167c8e7f85ae10b3e4719c00cbce10397e19932f,0x12044394c9e06cb98917809dc0c1271013c801f07af0278804b7e95cf,0x2408872b83c0d97304af00391e060057e400f2007c563c01e2012def7156f,0x404e080440181821e2b800e3b8027f817c4703df40b5e05f11c0f7d09a79997af,1,0x8aef,0x8aef,0x262fd5b7884f,0x22cfdca787ef,1,0x20c7221f207c20a6e0bbc5ae10fbeaf70b5c21f7d7003e478ece25be6719836f,0x1063910f83e112377bb85ae10b3eb670b5c2167d4ce00f93e37b8a87e1985af,0x24010fc81801e00b9091780a3c0071049c400f22080f007880ba7e884f,0x120087e4017001c017204af00384e00388015f9001c8857bc00e202e9ef707ef,0x101372003840181821e27801e47802af817ca10fd02d7817ca10fd1067998a2f,0x70e,0xb37f,0xc0ff,0xce7f,0xb38f,0xc10f,0x6fe,0x59e,0x5de,0x55e]
  | 2 => #[0x20002444400c6f0007c024440208f083030035c0c00117000003c02400647091c620ffc1801ae0050008b8013e0035386be006b80140022e00cb85b7901b1f,0x43f7a4df169e37186f,0x43f7a4df169e37186f,0x8aef,0x14b78197856f938ee081e1efcee081e833d02cf854f,0xc90f,0x60e,0xc11f,0xb39f,0x63e,0x43f7d9c76fcd8f8aef,0x78e555e47187f,0x115de333e894f991f,0x1151e67ffc56f9b2f,0xc84f,0xb41f,0xc19f,0xcf1f,0x78e555e47187f,0x115de333e894f991f,0x1151e67ffc56f9b2f,0xc84f,0xb41f,0xc19f,0xcf1f,0x539e87b5e11abe2153cc6f99c8aef,0xc66f,1,1,1,1,1,0xa5ff,1,1,1,1,0xae1f,0xbb9f,0xc91f,0xb38f,0xc10f,0x6fe,0x59e,0x5de,0x55e]
  | 3 => #[0x10001060603378003e0606031013794544d47e005002060d1f8ae00b800cee1033b804cee00560abe07f2225cd92f0001dcf,0x1203bb18d798df,0x1203bb18d798df,0xc66f,0x6ae,0x60e,0x68e,0xd02f,0xd08f,0x63e,1,1,0x197894e513f4f191f,1,1,1,1,1,0x16fbea7372121f,1,0x26729dc86bca3f921f,0xe29dc8fbc91f945f,0x13143e493cc44fab1f,0x17137e133cc44fb89f,0x26400f7d9ff969f,1,0x9ddf,0x9dcf,0xab7f,0xb8ff,0xc67f,1,1,1,1,1,0x71e,0xb38f,0xc10f,0x6fe,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | 4 => #[0x100010002000203378003e063003804de531238be00060178002de0060178000054be0178412e01032b8004c28f802809c07f009ca1a3d80006a78001dcf,0x1b0c4b0ade337cd9f98df,0x1b0c4b0ade337cd9f98df,0x8823ce8b705cb705ff0b9d58e40b9e3f347f,0xc0ff,0x60e,0x68e,0xd02f,0xd08f,0x63e,0x2000406e720dcdf0dc8103de44005afdb3bf,0x80029b9c89d743d3f273f07825fa121f,0x22097072f0c9f4227c8ff991f,1,1,1,0xa2460f,1,0x2000adf2275d0f4fca07c25fa121f,0x140e5e193e8d4f991f,0x10dbe8dfc36f9fbf,0x1095e96bc257a1ef,0x401f7a2d5f,0x289ff0410f,0x401f7a485f,0x4412e44410201b805e100a1e56fc63f81eef,1,1,1,0xc66f,1,0x10dbe8c7c36fa01f,0x1095e953c257a24f,0x401c7a2dbf,1,0xa3bbf,0x71e,0xb38f,0xc10f,0x6fe,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | 5 => #[0x80008303019bc001f0188080ac088a88aa3c0c0040c13f00083c022f03c0170021c0202040fbc005e0008b84021e43803e024b9802be10119e0013f1b3f,0x22277288f97824f98df,0x22277288f97824f98df,0xc66f,0x6ae,0xc10f,0x68e,0xd02f,0xd08f,0x63e,1,1,0x19785be511f5f191f,1,0xe29dc8fbc91f945f,1,1,1,0x16fbea6c73945f,1,0x54ee50de26721d7f,1,0x2733e1e503821faab1f,0x2167c7e03858e03821fb8df,0x1311547fb7169f,1,0x9ddf,1,0xab7f,0xb8ff,0xc67f,1,0xcc3f,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 6 => #[0x200022002000020c000170007c02402020205022220022044f08100010300045c03f0000083000038f0101022b8004408ae0002060008b81ce310cb90e543952e6000a7a4e00d1e0013f01b2f,0x153ba945798df,0x153ba945798df,0x810bce72203cf8784dfebca1bcfae,0x6ae,0x60e,0x68e,0x5d71015fc3cb880afcd8f803cf4169eff2054f,0x2042f53cd972b9ce706984fdb802d7a2139f,0x204233ece093e1f02df0d0abe1f033fdb802a7a213ff,1,1,0x65ecba8fb7991f,1,1,1,1,1,0x5befa99981f,1,0x9dd4513c44f9ddf,0x9dd45a7c44f9dcf,0x4cc3ef9ab1f,0x2620fccfdf98df,0x2e1f7cd69f98df,1,0x9ddf,0x9dcf,0xab7f,0xb8ff,0xc67f,1,1,1,1,1,0x71e,0xb05f,0xbddf,0xcb5f,0xae1f,0xbb9f,0xc91f,0x59e,0x5de,0x55e]
  | 8 => #[0x10001005000203378003e013064f844441ac0005e0008b800001e000200382e017840ac0480207880bc00117000013c01f20121c0413fc00014e0119e0016f001b2f,0x47bf9aff1c1f4c7078f,0x47bf9aff1c1f4c7078f,0x8aef,0xb37f,0xc10f,0x68e,0xd02f,0xd08f,0x63e,0x22c103c59fc13f,0x1e3b6e5f87bfe149f,0x112e9e81bf01d790ef,0x144be207d0857d060f,1,1,1,1,0x1e3b6e5f87bfe149f,0x112e9e81bf01d790ef,0x144be207d0857d060f,1,1,1,1,0x836f,0x860f,1,1,1,1,0xae9f,1,1,1,1,1,1,1,1,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | 9 => #[0x2000220400040c000170007c02402024050222200a049f010001180045c00027000103000038f012022b801408ae000230008b80011e0243950e024380827f800003ff00d1e001170001b2f,0x929d5af0853c8671266f,0x929d5af0853c8671266f,0x110af911978819ff3b3339fae,0x400005e3b85e78d4f0793e0784cfa89f,0x60e,0x68e,0x8135c0088197e8d6f81fcbf0c6f,0x402e09782e0d15be173d102ffa89f,0x80a7f075e12f05c1a0b3d1032fa89f,1,1,1,0x47becba835799c3df0a243f,0x254f65d423bf0846792242f,0x40029e42abee214f22d5f,1,1,0x216bd0297805ff40a5e036bede06014de097222125f,0x88057f47b841fa3dc7dbc207a5d036f,1,1,1,0x8825d0821fd4478aef,0x8825d08597d4478a8f,0x836f,1,1,1,0x8aef,0x8a8f,1,1,1,0xb37f,0xb31f,0x71e,0xb05f,1,1,0xae1f,1,1,1,1,0x55e]
  | 10 => #[0x40004180d80de10f808840841804e10011001109060531b78441e00f8452e210207de04700045c000016fc026780045c00005749ddf0845c21d7187f,0x444ae0511fb718df,0x444ae0511fb718df,0x8aef,0x6ae,0xcb4f,0x68e,0xd02f,0xd08f,0x63e,1,1,0x22237c552fd7c17186f,1,0x5421fa9dc8fbc91f945f,1,1,1,0x5befa9dcb945f,1,0x2a97c4ec32f99d7f,1,0x2772f371ab1f,0x2772f371b89f,0x1b311547fb7169f,1,0x9ddf,1,0xab7f,0xb8ff,0xc67f,1,0xcc3f,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 12 => #[0x80008800800881081bc001f009019c088a8993c20400a0704fc000f0008810803ef35384cae00503827e005060178c82e06037954e0229b9827e022b850034784fc471d9e9d992df,0x6c045784bf0115e12ff6edb86f798a8f,0x6c045784bf0115e12ff6edb86f798a8f,0x40045e379dae09107e6f5dc243c0467831f06067335e767078f,0x6ae,0x400005e739433f8383c0e7e5e079ee3378cef999e151f,0x68e,0x485e3b9ae10bb9ce0071e277c0d17803cf37f8487c9e9878f,0x20f0f032f479cde195e0f7d83304eeb80e9f8ce0e787e7a3a054f,0x2198f81bbd2e379ee039bb11eeb81e6f8ce0e787e7a42054f,1,1,0x9cdf20de666f05c6ff132f,1,0x1b0d7835e9788907945f,1,1,1,0xa81f1c3e67066f7151f,1,0x99c877cce0cd00785af,1,0x1115f4133ce4cdee7f8bc79938f,0x282cfde0e8944f8aef,0x2670666bfc944f8a8f,1,0x85af,1,0xab7f,0x8aef,0x8a8f,1,0xcc3f,1,1,1,1,0xb05f,0xb38f,0xb32f,1,1,1,0x59e,0x5de,0x55e]
  | 13 => #[0x1000110011001021107b804804808848de11111122112f8408408c0022e00000784004084401c790110923c2244229f081180045c00004f0108803ff2125388454e30008b80000ae10119e21170801b1f,0xa8a3faa1bfe1cf62121f,0xa8a3faa1bfe1cf62121f,0x56ee06b841bf86bc1af02b6f,0x6ae,0x60e,0x68e,0x20170083f0073801c7809cf058bf2f036f,0x830089f00738085780a2f03cff2f03cf,0x212f0053c02a3c016780a8f03c3f2f042f,0x26632fdc65f9b59f,1,0x56a7999bc171997af,1,1,1,1,1,0xf1d559f18df,0x5b2799c9997af,0x51dfa67f,0x5307a66f,0x107fe9272b7f,0x107fe92738ff,0x107fe927467f,1,0x9ddf,0x9dcf,0xab7f,0xb8ff,0xc67f,1,1,1,1,1,0x71e,0xb05f,0xbddf,0xcb5f,0xae1f,0xbb9f,0xc91f,0x59e,0x5de,0x55e]
  | 15 => #[0x80108108101fc0866df182df108b841808e00201f84000e102b014b8002ff81380fc2026f071f0001a9e001170001b2f,0x20002b76b2dc0ccb70070fb440b1e7f1b2dc171b8dc171b8dc1f73c387c5d7d8aef,0x20002b76b2dc0ccb70070fb440b1e7f1b2dc171b8dc171b8dc1f73c387c5d7d8aef,0x400009e7b949e00b949e00c5e073a93c5f39897ce62673ca219c39fc5d7d8aef,0x400009e7b949e00b949e00c5e073a93c5f39897ce62673ca219c39fc5d7d8aef,0x60e,0x68e,0x8aef,0x987f,0x63e,1,0x40012e41b8dce1b8d8e069f2202dbec40438f9bdb704fc11728034f40c1f6c72054f,0x41dd7a12df,0xb36f,0xb36f,0xab7f,1,1,0x5177f81b2f,0x40012e41b8dce1b8d8e069f2202dbec40438f9bdb704fc11728034f40c1f6c72054f,0x805d2093c3e002131f80387865f7f91b0cfecb8267811cb760de81c8167c2d7a1e3854f,0x100ba500444c7e0311df37071f46433f821784cf02396e429bb46e46383f7a1a3878f,0x80009c03f125c374b0dc187c707880bce2042026f3bcbcd8845c21af075cc7212df,0x1000137807e24b8de8637818f838f102378008404de78801fa2c402af87ef21407ec72054f,0x11023810210120601385e3b80e53ac422e10a785f799fd433fd10427ba2054f,1,0xc0ff,0xc0ff,1,0xab7f,1,0x41ac12787c00246170052f45c70383bf85ff049f77009c4f60a681c8167c2d7a1e3854f,0x41ad00408c2e070d5e8a8e0709bf87b9ebb804e2790b346e46383f7a1a3878f,0x80009c03f20dcdf0dc183c3ae16be202f1880bc2000f1c44420845c21af075cc7212df,0x20002700fc86f39c6f030f0071e2046202f08003c72f2e820353c435e025bec72054f,0x8811b880bc200a0c02f09c8f03c9f20845c21d7381d54357d10427ba2054f,0x71e,0xb38f,0xc10f,0x6fe,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup1 (n : Nat) : Array Nat := match n with
  | 2 => #[0x8010318301bc08a2a2402b00c0a0c003f05c0c13f0809c040715c0d70900a9c0470004bf00002b9d8e015b600538048033be1097e20034fc4036e,0x220771baf19debf18ef,0x220771baf19debf18ef,0xc8af,0x60e,0xcb4f,0x68e,0x8aef,0xd08f,0x63e,1,1,0x11ef85be511fdf191f,1,0x254f129c8fbc917946f,1,1,1,0x5bef91dcb946f,1,0x154be2773719fbf,1,0x9dcbd9ad5f,0x9dcbd9badf,0x1b310549ebf16af,1,0xa01f,1,0xadbf,0xbb3f,0xc8bf,1,0x71e,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 3 => #[0x40004014540cde000f804180480c7e0060b8007e360600b78404e000226f8006c18069e01200b7800009e88403b600538048033be1097e00234fc4036e,0x808855f13be353c2e7f8407a243f,0x808855f13be353c2e7f8407a243f,0x2028f3a1fc8f07ff72065e427bd8e20beff1b1f,0xc10f,0xcb4f,0x68e,0x8aef,0xd08f,0x63e,1,0xb3bf,0x21cbcd9f8a4f163e470186f,0x2253c9e3db88f79a61f,1,0x4d67a5c77200bbc48fa43f,1,0x89a7c6cb75550a43f,0x80337c6758ccf0b1e6a7cc6e78aef,0xc9cf,1,0x165b835e22c9e4725ff,0x460fa43f,0x2b7186af363880fadbf,0xce6f,1,1,0xa5ff,1,0xc8af,0xc05f,0xc66f,1,0xb62f,1,0xc8035c1a3ce9ea7b0c3478c9f30384d97d878f,1,0xb05f,1,0xcb5f,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | 4 => #[0x100011005001012007000f804cc04804e13306002f8cc048021e00101200073e4020240e7088830027c204024000b7cdcdc40044002e6538056d8014e01200af852be00097e20034fc4036e,0x881d5f3191ebf18ef,0x881d5f3191ebf18ef,0x44421fdbc8f5076f3307e58bffe,0x60e,0x90609c3f0c6f141e696fc307878f,0x68e,0x2c07c5a78a9f37bb6cfae,0x8059fdb3219e517c5a795ef,0x8131fdb305de517c5a7964f,1,1,0x133854ea363fdf191f,1,0xe11dd459fc917946f,1,1,1,0x5b179a3c50f3946f,1,0xa89f34f8432f99fbf,1,0x2730f3d9ad5f,0x34167decc3b7b36f,0x13b39eccaa7b30f,1,0xa01f,1,0xadbf,0xbb3f,0xc8bf,1,0x71e,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x8aef,0x8a8f,0x55e]
  | 5 => #[0x2000260c0c06f020bc02402770011c00e7303075c0270303003af012013b8008e007398183ae00b9faff000029ddf084bf111a7e403718ccf,0x22077556dcbf18ef,0x22077556dcbf18ef,0x7fe,0x60e,0x878f,0x68e,0x8c6f,0x8ccf,0x78e,0x2a07cdd799c98a8f,1,0x44ce2545fdf191f,1,0x2582963c917946f,1,1,1,1,0x44ce2545fdf191f,1,0x2582963c917946f,1,1,1,1,0xa01f,1,0xadbf,0xbb3f,0xc8bf,1,0x71e,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 6 => #[0x100011500503378003e011b981be00b801ce60600d01380140c1d783037c0170027c0c0c01a08f115a00d3c44016f000029ddf084bf0011a7e403718ccf,0xb2dd5581bbd08f878f,0xb2dd5581bbd08f878f,0x25f4831f4f83bf849f29ff61bfc9679d9e87ef,0xa8af,0x878f,0x68e,0x8c6f,0x8ccf,0x78e,0x2a13f5e1c1e766f7585af,1,0x21c3d517f7c2dfc3f785af,0x1129e4f5126f167e623fae,1,1,0xcfc2ebc4be490f985f8aef,0x5c4be0b96e90f9f4f8a8f,1,0x21c3d517f7c2dfc3f785af,0x1129e4f5126f167e623fae,1,1,0xcfc2ebc4be490f985f8aef,0x5c4be0b96e90f9f4f8a8f,1,1,0x9b1f,0x7fe,1,1,0x7ae,1,1,0xb38f,0xb32f,1,1,0xbddf,0xcb5f,0xa8bf,1,1,1,1,0x55e]
  | 8 => #[0x20002000020000240200e0022002200c0226f008080808300809c200220022a4f00010001103ef00001201004f840180453e010601073800454ae00022a78804032e011cb8041be54388257a6ff,0x1625e01f01d7f,0x1625e01f01d7f,0x6ae,0x60e,0x68e,0x63e,0x2e7700fc03f00fc027007c0147c167807c0577c367807c15f1a3f,0x269700fc03f00fc027007c048fc197807c01ffc367807c15f1a9f,0x18b803e04b803e0af81c7807c01e7c1c7807c01e7c367807c15f1aff,1,1,1,1,1,1,1,1,0x65e54de15f118ef,0x4ce54de1df298df,0x1c54b3e0671fcf,0x1454fbe2671fbf,0x9dc01f0301f,0x9dc01f03d9f,0x9dc01f04b1f,0x70e,0xcc3f,0xce7f,0xadbf,0xbb3f,0xc8bf,0x71e,0x6fe,0xab7f,0xb8ff,0xc67f,0x7ce,0xb29f,0xc01f,0xcd9f,0xb05f,0xbddf,0xcb5f,0x59e,0x5de,0x55e]
  | 9 => #[0x8000800008000090080380088108110089bc02024024402027080088008a88004bf5078000888013e100120114f804048041ce00530073808e0007fe4400a71008a9c4020df18035c015f19c00d7005bc00bf0daf,0x2889354533d1081f842f,0x2889354533d1081f842f,0x481ae0f83eef842fd5203f,0x60e,0x68e,0x63e,0x22f1299c17bc5e35fe357c46e78c6f,0x26ac19bc9e795511dc70ccf,0x2a1a3c0433f89c323c5e19df4373f8e,0x4ccae06b85ae0ef9c65f9b59f,0x2888954503d1081f842f,1,1,1,1,1,1,0x5112a8b27a146f,0x1623e772152f,0x28f3c32fa02f,0x2987c32fa01f,0x9dc9172dbf,0x9dc9173b3f,0x1053832fc8bf,1,1,1,1,1,1,0x71e,0x6fe,0x11a3e38fc4e9383e0f90167d50daf,0x11a3f02f49c1f07c80b3cd7fd0daf,0x83af0f83e729b8557d51dff,0x7ce,0xb29f,0xc01f,0xcd9f,0xb05f,0xbddf,0xcb5f,0x59e,0x5de,0x55e]
  | 11 => #[0x20040004000024400e04204204402271009009100c00280298004bf00000780000488013e10220190122019005300097e00004f110065c89718007c15f0077c001f05bc000353c836e,0x4856eaa0cbe37bc036798ef,0x4856eaa0cbe37bc036798ef,0x120279d50e54279433f99ca237c3e457e61f7ffe,0x60e,0x68e,0x63e,0xb9007c80b3c2ff9007c80b3d1b7807c0423d3ae,0x2a2a0bbc03e0b36febf005af07b904278ccf,0xa8d3f5069e01f058dff5f802a7831c81fbf8e,1,0x8daf,0x47be125baa8a1f991f,1,1,0xa8df,0xb65f,0xc3df,0x5b179989c488670daf,0xc9ef,0x38c963c032f9e1b4f,0x28c9f3c432f9e1b3f,0x11abf4871dc9171e28df,0x356529171e365f,0x272529171e43df,1,0xa02f,0xa01f,0xadbf,0xbb3f,0xc8bf,0x71e,0x6fe,1,1,1,0x7ce,0xb29f,0xc01f,0xcd9f,0xb05f,0xbddf,0xcb5f,0x59e,0x5de,0x55e]
  | 12 => #[0x800080010000090080380091080090089c02440202402c700028298dbc00000f000009008027c200240320202402b7029884bf0000278c014e543950e300538c02be00ef801ae00b78000069f8ddf,0x5b2e4163e2cfc1e7a46ac4f,0x5b2e4163e2cfc1e7a46ac4f,0xa93c0f1fc5f13c1fbc9e0aff2ff361f,0x1231381e0f827fc69dcd723d9f,0x68e,0x63e,0x5c84c7c3ca1cfcd87807c063bd3ae,0x2a24f72075f051fec0bf0ccf,0x121a9eac72074f036de0c34ff8e,1,0x1979808d67b0d3f007fe6b7018ff,0x267371ca34fd869f877c6b7018ff,1,1,1,1,1,1,1,0x6f596e01119f8042ebcc5178268f,0x6cd96e10161e8222ebcc6378a67f,0x45b7a5c2dfd0e00163ebf01b3f,0xd876f53a2eb000a1e183c3b7a0ebf0215ec72078f,0x9c80050fd06de81bfc607a0c1f0269ef72078f,0xbc7f,1,1,1,1,1,1,1,1,1,1,0x7ce,0xb29f,0xc01f,0xcd9f,0xb05f,0xbddf,0xcb5f,0x59e,0x5de,0x55e]
  | 13 => #[0x800080011009803800881080090089c0826002074110000bda42700290089c0070800900fc00700809015c002260012fc1ce2200ba0805e091e73002f98de0bb80357bfc12bc4678ddf,0x2cb7529c28bccfe6f88e0381b782897c31fc48f96af,0x2cb7529c28bccfe6f88e0381b782897c31fc48f96af,0x40411e0238bec038367a5c2dbc4e063eb27054f301f8dffa08af,0x60e,0x400202b7881f539541ffb87df2381efc35c2423cdc9cfa03cf,0x63e,0x207280006af238fe099e0208c03f1fd17132f0e1e0187c177817bf,0x15113127947e0065e4a187e1e415fea927158f1b85778ccf,0x4502eeef948e0091f8025fbfc0e7dfe12f89e259e2d7c4af83cf,0x26632fdc65f9b59f,1,0x596e17193ea1ffdce433f87e18fe1abe477788af,1,0x165b846afa98b4f33f82e06dee705af0cbe263c96f83cf,1,1,1,0x100fb03ae7384a5fbfc31fc27f99a6f,0x135fe67f2d5f,0x925c54f0b7f3b845dfbfc0f7cc8af96af,0x135fe67f31df,0x114af8a179ccc43d0c0dbc91796af,0x2253c21789c27013c444f02bf0b8807ab2f,0x4c6e1f8a09ce057e1739c26bdc667b00f,1,0xbebf,1,0xadbf,0xbb3f,0xc8bf,1,0x6fe,1,1,1,1,0xb29f,0xc01f,0xcd9f,1,1,1,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup2 (n : Nat) : Array Nat := match n with
  | 2 => #[0x400045454c5c0141808884e049e200a00470017c00040002f0dbc427107c0440770911dc00473fc00000dfc810e28b9fe00002b803be000fa7e21a9e41d7409cf,0x596e0bb0427d2a4f7fbfe,0x596e0bb0427d2a4f7fbfe,0x7fe,0x60e,0x89cf,0x63e,0x8c6f,0x8ccf,0x78e,0x1353f46cbc1e3d887bfe,1,0x40357b2a1f0d5e2dff6e,1,0x492e214f9f9f16af,1,1,1,1,0x40357b2a1f0d5e2dff6e,1,0x492e214f9f9f16af,1,1,1,1,0xa02f,1,0xadbf,0xbb3f,0xc8bf,1,0x6fe,1,1,1,1,0xb29f,0xc01f,0xcd9f,1,1,1,0x59e,0x5de,0x55e]
  | 6 => #[0x100012225331b81004888244181827e0609331f8c0e3510a5e4201970bc2a32a2a29f01c6177c02de15195151cb8c44f99d6f,0x72e0bde0c3eee2119f84233c257a66f,0x5710e51383bf860f0ede183c4e7a42f,0x2b7064febaee2119f84233c257a6cf,0x5710e513838f866f0e1e19bc4b7a48f,0xc90f,0x60e,0xc11f,0xb39f,0x63e,1,1,0xc60f,1,0x52ee338ce3382c799bc40725ef,1,1,1,0x987f,1,0x4ce0cdfd70abf11abe27f17c07260f,1,0x212fcee62c3e6a0fbdce378bb795df,0x212fcee6113e6a0fbdce3792a7957f,0xc1abdd2709bf167e36bc9c792df,1,0x2029fc2a7882f0d7801e78bc52f1dcf,1,0x20f3dbe293e54f65cc824bccff884f,0x20f3dbe0e3e54f65cc85abcd2f87ef,0x121781f7d3c41a3c86a795248f,1,0x425fa1ca8f6bc2357c43cfe9a2ff,1,1,1,1,0xae1f,0xbb9f,0xc91f,1,1,1,0x59e,0x5de,0x55e]
  | 7 => #[0x10001000200020331b81018c5e012011b94dcd4e0002000538c6e017800089e0178412e014b80016f80010004fc02713c0203c0008000677881081d6f,0xd8622460f,0x54ee179130e,0xc8622466f,0x551e139130e,0x60e,0x68e,0xd02f,0xd08f,0x63e,1,1,0xc60f,1,1,1,1,1,0x987f,1,0x99c00277484f,0x38020774a8f,0x4e379880337f,0x4747988040ff,0xd98804e7f,1,0x32086bc36fa1ddf,0x3208fbc257e1dcf,0x1381f2f0002b4f,0x11c5f2f00038cf,0x2f0f600c64f,1,1,1,1,1,0x71e,0xb38f,0xc10f,0x6fe,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | 8 => #[0x1002000200020331b810cc5e012010b8dcc2e1f80008000be0b80008001805e000203f805e102b011b8ae0003824f881083009c07f009d3f2024f1021019de2042077081081b2f,0x8000898fc0c209711dc0c2a707fc07722219c170ccf17de767212cf,0x10000231f818412e23b81854e00d5e470b1f03b9110ce17beeff212df,0x10001130b802e104b891e00b853e00a9e08f22219c3f0c6f339e7672054f,0x10000230b802e104b891e00b853e00d5e5f0b1f0479110ce337eeff2055f,0x60e,0x68e,0xd02f,0xd08f,0x63e,0x5c47986f,0x2000a70c2097009dc0c00103d27ea31be0771d8bc7701ca7125f,0x80011ce720dc6e70dc0ebd8e910471e00afd6e081e8f70fcf,0x10a9ee70baf0b80acfa63f,0x1063e9f0bbf2384be7a63f,1,0xc4224dc13f3c0001081dd10022740035c6c7c027f986f,0x10001b9e0170404f,0x2000adf20dc6e70dc6163e9ecc3f80dc5703ff4b3b6e,0x2000a70c2097009dc0c00103d27ea31be0771d8bc7701ca7125f,0x5c47e069eb7030197c0163c36f97cff5ecdc671867f09fe967192df,0x2e45f68a8989c03f19c12bc4e0e3f786227ce9e0e5e8f71951f,0x188104b803e00c9e0373ce4000840ee7979cdb815f987f,1,0x2670000c0771fc3f1fc3f4bd4287c7ff97bf,0x63078aef,0x10b5e3f0c0f0b80acfa63f,0x106fe5f0c1f2384be7a63f,0x4d77b47f,0x621121e005deee00017023d2e028f38035c6c7c096f8aef,0x10001c5e0170404f,0x1710b81d7adc0c0647005ef0dbe4759d2f743c673861f25be9671855f,0x172239ee15131781ce3382578bc1dfe71c41fb83ef2a1e8f71879f,0x620412e00f802f780e2f380000b811e8888cdb884f8aff,0x3af41ff,0x99b80005c08f2dc172dc174bd429fcebf8a3f,0x71e,0xb38f,0xc10f,0x6fe,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | 9 => #[0x800083030198dc08023730dc6170dcda0c10170300fc444f005c0d70904dc171110fc02f11123d801f04fc0c010fcc4378a8d99b3f,0x72e97aee1121e13fc677a67f,0x2a774fca26bcbe0395f7951f,0x56e97aee1121e157c647a6df,0x551e05dea26bc8e079cb7879f,0xc10f,0x68e,0xd02f,0xd08f,0x63e,1,1,0xc60f,0xb87ef42efe1fbc446f89d7f,1,1,0x88af4bb85444fb89f,1,0x987f,1,1,0x714ee18fe5f0964f21b8177a30f,0x20afc6779a831f538cbf951f,0x70e,0x9a831f590ffe8f43f2f,1,1,0x13f8177add80bbc2ff9164f065e17fc96fa1884f,0x14383e11df270083fa7848e638f042a7a60f,0xc8af,0x891c20fc41cfbdc26bfcd078a8f,0x388a27f19cf113e2212fcd8f861f,1,1,0x15087e11707ff7563988f8c7f,1,1,1,0xbddf,1,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | 10 => #[0x20002200200040c0004000c084440c044f0a830113d0000400027005c0004000270001030001000032f06022b8180a4e000200013802e000200047803e405cb8141278001000064f0600c5e0004000df0301b2f,0x440eedb3b40bbb11001d7b8825c888c7408303023c201abc015f9b998f,0x11002b88e4394ae352b8cec40ebe63b7c04b799c9981f,0x4411e7ba5e502eec440081e6209722243ce201703009c201abc084f9b8c0f,0x1100278be43949e75278cec40f7e639fc0ba799c98a9f,0x60e,0x68e,0x1787903bf9aff1b7f40ff2054f,0x107312be70bc3d059fa061f,0x80e3f312be7084bd059fa067f,1,1,0x710217d6bcdc7662125f,0x1070bde00a7024f6383e7824f129e6197cce04cd3e1c6b844c79938f,0x41c1d7809ddcf31c163f9e0e1e6227cce08cd1e24a78839f995cf,0x4c53fab1f,1,1,0x242d3d51f81bc660711bc29ff6e,1,1,1,0x40012e06de814bc307a052f3310179c412e9503a540e3380e06047848f80dc6f0f2139f,0x110049e2bfc405e00027101b8ae5b82e5b82e0ebe570bbf002b85ef987f,0x110210200027101b8c9e5b82e5b82e2a7e4f0c1f0027861f981f,1,1,1,0x22015fd3444fa682ef3810059e70e708001af01dcf,0x8853c86748825ce7f339fcc80000fbdce3f853f95c08f08248f,0x88140825ce66f3399bcc800045bdbe37853fa1c02708248f,0x2042f05d670008bc17005ff0b830785c01abc60f997c2d70bdc704b7cc32f9861f,0x4085e0b9ee0101782e0107e1703cf0b804778c2f313892e27382a1e7371885f,0x4c2bfa2ddf,1,1,0x71e,0xb05f,1,1,0xae1f,1,1,0x59e,0x5de,0x55e]
  | 12 => #[0x100000060360601b80003e00036033178058180cdcc2e3378c2e381101b8c9eaf8016dc544be7151538e1e7f8888ee2226f81806f78186f,1,1,1,1,0xb38f,0xc11f,0xd02f,0xd08f,0x63e,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 14 => #[0x40000040000400000800408434000888808008886e0015150200151238ccc00080005e33300020001384000008004084019791010011109c2a04002a25f19800100009c6600040008f010008108038f020022247808005453e30002000478c0008000ee1021010de2042077081081b2f,0x880adc200722dc172dc81770853c881770853c880bf01d6f,0x4400ae10eb8ae238aec00f8429e4c00f8429e4c00f85af81b2f,0x22027f0803d9731fcec7f205dc214f2205dc214f2202b6f,0x22004f081bc87293cea4f6007c214f26007c214f260292f,0x60e,0x68e,0x402e0d78145fd0c6f,0x20c06bbc0d9fd0ccf,0x21af06bc06cfeb8e,0xc7af,0x991f,0x1129eb706bc1af02b0f,1,1,1,1,1,0x2347c35e0d7807d7991f,0xd0ff,0x2a573fc22570f7c670f7c67084bf3380dbf5f09b3f,0x54aed202b88467e108cfc20dde67012bc34791b2f,0x2a861fcd49e101b8d0e979c10d7802a7a139f,0x55057fba83c20373a1d1118206bbc02d7a133f,0xa89a83c203719a1d111820a1bc02d7a133f,0xd0ff,0x2c7f59c247f0f7c670f7c670851f3370dbed71dff,0xb1fcf7109fc4233f08467e1074f337095f4f1dff,0x2c9972143f36378401e3cba22104117fa060f,0x164cb90ce761b8401e7cb9e5d04186fa05af,0x160361b8401e333f9ddddd041f2fa05af,0xca3f,0xcc7f,1,1,1,0x71e,0xb05f,0xbddf,0xcb5f,0xae1f,0xbb9f,0xc91f,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup3 (n : Nat) : Array Nat := match n with
  | 0 => #[0x200046b70007c02723c8f6834f7fb7441fee8affd5fb3e,0xc60f,0x6ae,0xc8af,0x60e,0xcb4f,0x68e,0xd02f,0xd08f,0x63e,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 2 => #[0x20002200200f7c04800e04784441e01f8411e0069e0133c27e09f80417ee8affd5fb3e,1,0x6ae,1,0x60e,1,0x68e,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 3 => #[0x20040c0c0c06f0228a8900ac030283000fc63f04998fce5701b39c2402b20cc0012fed2e6538056d80025f88bfd5fb3e,0x3610f3d9c84f,0x440ee0511ebf18ef,0xc8af,0x60e,0xcb4f,0x68e,0xd02f,0xd08f,0x63e,1,1,0x11ef85be511fdf191f,1,0x254f129c8fbc917946f,0x9dcbd9ad5f,0x9dcbd9badf,1,0x5bef91dcb946f,1,0x154be2773719fbf,1,1,1,0x1b310549ebf16af,1,0xa01f,1,1,1,0xc8bf,1,0x71e,0xb38f,0xc10f,1,1,1,1,0xcb5f,0xb39f,0xc11f,1,0x59e,1,1]
  | 5 => #[0x20002200200040c06f0200900809009009c222200a0c005f08100009c126d000040c00ebc0480481ce00506004f80004e0936934b994e0102b60010cfe295f005bc2357cb3e,0x22072bf6e97b9e97b3e,0x8853c8587cd97e146f,0x1000155f55f3982bf05bfdf086f255e6704ff,0x60e,0x4000557d03ff837ba4e281e22fc267e079f,0x68e,0x144444bebf2fdcf205af,0x20167f660977a22e9f,0x204c7f660287a22eff,1,1,0x26709cbfdb82e79bd2f101f,1,0x1c2395e20bcde978497946f,1,1,1,0xaa7df51d1e2716146f,1,0x154fbea5f17c2671fbf,1,0x4e6fc3ca075a8ad5f,0xb37f,0xb31f,1,0xa01f,1,0xadbf,0xbb3f,0xc8bf,1,0x71e,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 6 => #[0x400440044004cc1678090090090408888881c220f0810809c200cbc4004cd8e201202b8440e11278404e10071e670f1049c232708040f30c7e36f0f3c233cb3e,0xb37f5fb3e,0x6ae,0x2c37cd8f84ff,0x60e,0x1779ebf079f,0x68e,0xafcbf0c7f,0xafcbf0cdf,0xafcbf0d3f,1,0x73e,1,0x9d7f,1,0xab1f,0xb89f,0xc61f,1,0x70e,1,0xcc3f,1,1,1,1,0xa01f,1,0xadbf,0xbb3f,0xc8bf,1,0x71e,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 8 => #[0x8000018dc66375bc7a00a00a70011c00a70028017c0e7091cff0028029c00470029c00a00207c014014e00238014e005001a7ec2cff3e,0x2c574bcb67c3ef908f,0x54ee167e773c53f9b7f,0x2c4f19cf6fc2cf854f,0x493e167e787c56f9b2f,0x2a2719cf83c2ff84ff,0x122fa5e5c7e227f3e,0xc11f,0xb39f,0x63e,0xd0af,1,0x986f,0xc60f,1,1,1,0x9cebf,0xc3cf,1,1,0xa5ff,0x95c6a2a7c2bfa35f,0x95c6a2a7c9afa2ff,0x282a7c24fd31bf,0xd0af,1,0xc8af,0x9fcec16bd2b7884f,0x9fcec16bd9a787ef,0x13f9c2ffc8bf,0xa60f,1,1,1,0x14b853fc43f,0x6ae,1,1,0x14f873fd327f,0x89d041ebcaf795ef,0x89d041ebd1e7958f,0x608747d327f,0x59e,0x5de,0x55e]
  | 9 => #[0x80008303019bc080c64027f1030283037c01700035c3f49c06a709129c0cd601700005ff4b89ae6b00b80001f799c003ffcb3e,0x72e3397af98ef,0x498879fbf,0xc8af,0x60e,0xcb4f,0x68e,0xd02f,0xd08f,0x63e,1,1,0x72e511fdf191f,0xc60f,1,0x20fbc167ad5f,0x20fbc167badf,0x20fbc167c85f,0x1701e6c7152f,1,1,0xa5ff,1,1,1,1,1,0x14a9e1bfcc5f873f,1,1,1,0x224bd3d7e9d7f,1,0xb38f,0xc10f,0x6fe,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 10 => #[0x40081818180de0451512015806066001f9c2e087601f802e9100b9ce121ba408e00097f31725c02d736cdc3df0bfc2d3f3e,0x440ee0c4439ebf18ef,0x440ee0c4439ebf18ef,0xc8af,0x60e,0xcb4f,0x68e,0xd02f,0xd08f,0x63e,1,1,0x11ef85be511fdf191f,1,0x254f129c8fbc917946f,1,1,1,0x5bef91dcb946f,1,0x154be2773719fbf,1,0x9d9c5cbcc401f7a2d5f,0x170efe1c3cc401f7a3adf,0xd98803ef4483ebf16af,1,0xa01f,1,0xadbf,0xbb3f,0xc8bf,1,0x71e,1,1,1,1,0xb05f,0xbddf,0xcb5f,1,1,1,0x59e,0x5de,0x55e]
  | 14 => #[0x2020000a00a0663749c20a00a00ee6170029c017003991c0c005f002d8897c5f0100111cc702805c010470028027c0c7d3e22381d7805c00a700280089faf854458f901f,0x162ba7e66e3f670fcf,0x596e0059e21bd4279b7f,0x16278be063e91bcdf78aef,0x9093c0f0a5fe7a859fa6df,0xcb4f,0x68e,0xd02f,0xd08f,0x63e,1,1,0x986f,0xc60f,0xca8f,0xa67f,0xa67f,1,0xc3cf,1,1,0xa5ff,0x10fbe523c5456f8a8bf,0x10efe1c3c5456f8b63f,0xd8ab0a8f12f868fb59f,1,0xa63f,0xe313c8fbc37f9fff,0x83af287eec0c3d1c78ccf,0x41d799cec0c3d8b78c6f,0x176cba359dcf98c6f,0x1123e15417bdc53f9b9f,0xcf6f,0xb05f,0xbddf,1,1,0xb05f,0xbddf,1,0xb39f,0xc11f,0x7ce,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup4 (n : Nat) : Array Nat := match n with
  | 0 => #[0x2000002002002202400a03700035c00040000400022f005c2a00a0c005f0a8a808bc000172891c00a0002700088090028034f02000117807e00506004f854045e00013848e005000478048e498d3e01113075e022f0001dc00a000df1d983ff001087e00a00093c467901f,0xb2dc1720a8fa2119e57720a4f878c2ff8fcf,0x4004ae09fac36787c17706cf0f88cc53fa5c280dfc2bf9b3f,0x20048f02df9f84078d5fdb8ce1287e6704ff,0x80a5c8197f2e171f9713c8f759d663f279f,0x80fc03f5bc2708ef0cd7891d79e0078f,0x68e,0x485e3b98eaf8207850faf848fe040f1b5ebc700c6f,0x8011c060d3c07e0b7b0b82ccbffabcf,0x8057c026bc0eee0b7b0b82cc53fabcf,1,1,0x8057c7f27ce2d7dae42be66f0fcf70dce76b8fcf,0x8057c133cae0d7806af9034f3b8c4079d7f,1,1,0x22a705c2bbdcdc45e5ba402e73818786ef90a1e13fc6d7986f,0x22a66e22f19fd201739c0c3f33e90a1e157c6d7980f,0x222d7cee0d7806af975c6297c50e16b903778daf,1,1,0x4ae0d9e1abc36786af0dde6f183c20f037f4f82cf9b1f,0x444ce27fe726732f08035c13fcc2ef9b3f,1,1,1,1,0xcbdc02228bc8ffcbca19fd49c7c3c63f073f,0xe4fc4f06bc167197c00d766dc26bfc3fe,1,1,0x2029719c46bfcd1e28b8c0e2385038f9d7f,1,1,0xb38f,0xb32f,1,1,0xbddf,0xcb5f,0x114af853e11abe2167c8e2b83bf91c2a709a8bf,1,1,1,1,0x55e]
  | 4 => #[0x40004000040000480401c084084088044e2012012201800500530010b7e000444009f0800914808091480298039c05f000038f22005388ac8acc02de00007de67005bc0018233cb3e,0x1b34595e01b3d1333e,0x48ee7fad7b798ef,0x491e5339e5f8bbf,0x60e,0x68e,0x63e,0xa99c17bd49f9a0f,0xa99c4f3cdaf9a6f,0xa222f2f5f841f84ff,1,0x166de1d75a2146f,1,1,1,0x123b883179ad5f,0x123b883179badf,0x48ee0cbe6e1bf3e,1,0x1443ad79f8018ff,0x5421f91dc8ffc6d7e146f,0x2a8711dc98fc6d7a16af,1,1,1,1,1,1,0xadbf,0xbb3f,0xc8bf,0x71e,0x6fe,1,1,1,0x7ce,1,1,1,1,1,1,0x59e,0x5de,0x55e]
  | 5 => #[0x80008a8aa3c0c0c0240c7111101c23f0a889c20cfcd2e01200f80ee20396e113a1e4200f824ed085e6193c27e0093e233cb3e,0x115fed83f3e,0x6ae,0x2217e1cf84ff,0x60e,0x442fec5ff,0x63e,0x16c1ebf0c7f,0x16c1ebf0cdf,0x16c1ebf0d3f,1,0x73e,1,0x9d8f,1,0xab1f,0xb89f,0xc61f,1,0x70e,1,0xce7f,1,1,1,1,0xa02f,1,0xadbf,0xbb3f,0xc8bf,1,0x6fe,1,1,1,1,0xb29f,0xc01f,0xcd9f,1,1,1,0x59e,0x5de,0x55e]
  | 7 => #[0x400040008000048801c084084088044de201201220101f8014014c02ee0580000122004f840880453e0122010738014c02ee05922005388854e2206f8c02de0007fe67005bc001f0024f97b3e,0x925c8935437bc0367a2146f,0x925c8935437bc0367a2146f,0x24a03723c8f311c8f287ca143c0ded6cb943e50cfe675130f37449f83fe,0x60e,0x68e,0x63e,0xb9dcf2e0b3c2ffc5c80b3c9bf86cf0ef891042f9b01a2078f,0x4cad22e825de488c7059f0d9e01b3d10487831a2684ff,0x18b904679068f9b385e3b921eb38367806cf44121e0171a2684ff,0x6865f9b59f,0x2888c47c83e06b8733e,0x290287d059fa305f,1,1,0x40012e4b3ff818078798ef,0x80025c966843bc075798ef,0x80025c966879bc075798ef,0x4012798ef,0x58e48117123e8d7091f4213fdf191f,0x5e1e20178845ff3c45d7c090f946f,0x17920238457fc9c2667c47e796af,0x3487341f,0x545798ef,0x5b1798ef,1,0xa02f,0xa01f,0xadbf,0xbb3f,0xc8bf,0x71e,0x6fe,1,1,1,0x7ce,0xb29f,0xc01f,0xcd9f,0xb05f,0xbddf,0xcb5f,0x59e,0x5de,0x55e]
  | 8 => #[0x2000200040000240200a006002204200240262f0080900809009bdc000400ae000827000009008028017c20024027002024027000a60038571008028027c4027240272600257380003ef30cbe0032700029c0c0093c467901f,0x8a9c448197c8197863f9115e91a173c5e79aaf,0xa95c327c1e0a3f21b7d11ae0dbe00bf18ef,0x10023a50287c842f0cfea22bd234fbf8ccf,0x127178407c83efa440a1e0fbc00d8f8bbf,0x68e,0x63e,0x89d17125c4143c1cfc9ca872a38f117e133c307866f,0x1512455ebf005af3e38c3bf84ff,0x24bf181f5f83ae33143fd738c7f,0x1978c8c3f824f63f8005f781eff,1,0x1b7f98427bfca5719cff303cf12be001d3cfe44069e7f101f,0xa68f,0xa67f,0xb41f,0x22b7c81978017d29bb5436bf3e,1,0x2a2cfcae21b9cd122ce337be6642700018ef,0xbc7f,0xa68f,0xa67f,0xb41f,1,0x1503a064fc27f,0x11b7ebf6ac4f,0x1c01e5e533ccdc4af9d8f,0x1411e3e5c7ccdc4af9d7f,0x8017d0859fcdce1e5f7751bf84ff,1,0x5c008eb4dd15bea34fe8d9f84ff,0x99cb8f,0x99cdcf,1,0x49c41f99838f7217910b47826df,1,0x7ce,0xb29f,0xc01f,0xcd9f,0xb05f,0xbddf,0xcb5f,0x59e,0x5de,0x55e]
  | 9 => #[0x40004000800088801c00440840048044e049e200a00226005f0002889c0003f3a8089c0202402a4f081100adc24405700089800c3ce2028f11037c40016404df1805bc0000fbc0c327805bc000d749c233cb3e,0x4856ea0cbe015fd6e978577873f433b3e,0x808f2f5380eaf836fb41f,0x404417f7c1bfc69fb9c157d0f784ff,0x60e,0xc9d93a167c6e0193e167ede221e7c70c7f,0x63e,0x46e1bb6e4c435ebf0c7f,0x1543b112ff1cbf18c7f,0x3b7261effeb9c6678d3f,1,1,0x99ccb750bef5b82d78cff33f88467901f,1,0x4856ea17de67f058f0bbe18bc3a7a16af,1,0x1015df5f007d8abbf3e,1,0x204876065f23866fa9b4f3478859f8daf,1,0xbebf,1,0x2a337c8e19bea2a3267628df,1,0x2a26a0f065f51c4f83bfbaff,1,0xa02f,1,0xadbf,1,0xc8bf,1,0x6fe,1,0x2e757c971602cf40bff672aef,1,1,0xb29f,1,0xcd9f,1,0x2183d1be0075e1c7c367e0b5f672b0f,1,1,0x5de,1]
  | 11 => #[0x1101010101013317804804804818e102102038081e01201138047e6b80404ce0804801ef8101c044f0089c023f5bc67240127c0a4e0107fe6193c27e0093e233cb3e,0xb36fdbb3e,0x6ae,0x2c33cd9784ff,0x60e,0x1731ebf09df,0x63e,0xedcbf0c7f,0xedcbf0cdf,0xedcbf0d3f,1,0x73e,1,0x9d8f,1,0xab1f,0xb89f,0xc61f,1,0x70e,1,0xce7f,1,1,1,1,0xa02f,1,0xadbf,0xbb3f,0xc8bf,1,0x6fe,1,1,1,1,0xb29f,0xc01f,0xcd9f,1,1,1,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup5 (n : Nat) : Array Nat := match n with
  | 1 => #[0x1000000002000222007010102102210137a4e00050053002f8544be0003b80140004e00022207384088064048856e005300af800440011e2206f8806c872e300af80044000ee0060c9e13f0037c0a0008233cb3e,0x1011cbb021f8acfa0e3fb701c665f16af,0x152b840e079fe0afe570b7f32b85bfa5db718ef,0x162782e6c478357d2a9f7fbfe,0x60e,0x80491c187f6cc1cf843f127e0f7d1578c0f,0x63e,0x171238ae0a5e17bc3bfa12f16b8547bb8bbf,0x1312f89e0b1e4c3c3ef934f16b85779c0bbf,0x114163f54217dfe5216b85a78d3f,1,1,0x4ce055e7e666f37c3716df,0xca3f,0xb65c4297bcce05cc75796af,0xb17f,0xbeff,1,0x4068788d5fa1f7e492f0daf,1,0x6f456fd50065f3bb8027f964f,0xa66f,0x4051e72381bf8366ddcf16af,0x80a3ce47037f06c363fcf16af,0x36028f391c3f45c0d8147c7eeb84df8fdd72d7f,1,0xa02f,0xa03f,0xadbf,0xbb3f,0xc8bf,1,0x6fe,0x4d7f9b56f,0xd3c28f,1,1,0xb29f,0xc01f,0xcd9f,0x136be176305f,0x471fb63ddf,0xcc6f,0x59e,0x5de,0x55e]
  | 3 => #[0x2000000022000440200a006000022220440262f0208008802980083c00a0004e00077000880009c00044020c42708110001c0091003df00027013b800440011e2015107388000e4810e302087e002200077030064f001938000ee00500049e233cb3e,0x2cb705c12bc40f94bd4f196f34f848f8fcf,0x2a5708b3f6b85b7a5ca743d0ff289f,0x58fe1f83a7851fa5339027b85c1b3ffe,0x2028f08b3f6b92e0cbf09c728ff,0x4502ffed99fda26fc1e7895f1edfaf00c0f,0x63e,0x15352b85df975c973c667be89df,0x24ca5264bc177979f37b85478cdf,0x100107fbd709af07be36fcc3bfe18dcbf0d3f,0xd0af,0xa68f,0x870f220fdf4513c357b7d0f6c0fcf,0xa14f,0x5196e191e2710d4f32de665f16af,0xa070f3b86af945d726d3c3af88fcf,1,1,0x8b7f5386af97fc6715ca3dfc05af8daf,0xae9f,0xb13f,1,1,0x99ca19fde059f8074f327825fa89f,0x2671d74fca0f3fc00253fc2ffa89f,0xd0af,0x58217b71c4bf0091f1f81eeb3a0a6fe860f,0xa31fd4327c1e54e1e6617097f,1,0xa04cf47828fcd925f5475e133c3fe,0x106063300ba21b4de6f8b97afbf,0xbecf,1,0x65e2a788b8e04afe5c0728af,1,0xc3af,1,1,0xc01f,0xcd9f,0x32f58caf70075e183e35be1b8c1f908f,0x99d2193c397c8fc16c020bd467854f,0x10c075e1b6c017bc86a7ab01f,0x59e,0x5de,0x55e]
  | 6 => #[0x40000004040008881806e000f80404040488fe0002100530010780480004e0003b8180004e0002221512f840881f7802980093c000270001dc2a0008f100a8c90065c401971800843f510003b8018031f803037c0a4a702c5c233cb3e,0x9098c4bc20afc5e89780fffebfc5f08fcf,0x12010debf04ff3bd63b080798ef,0xb1fc015fc9e53bfe1338ee17dea23ffe,0x60e,0x22e17fd3e0c3f217fe5ee32b8ea7d09cf,0x83cdd732f71c076fef8fc7d078f,0x150380317c85bf10f3e83bc4a7784ff,0x882866f7b88bfa99c39fe601878d0ccf,0x101d784d79fd6f2bfd63b3e6015f89aaf,1,1,0x13398ae0f85afb5c267ccabf85daff10ef,1,1,0x4046a78853c197cd0d9788fcf,0x121c2b987e061fac4708dc6407030fdd2101e458fc4e7901f,0x9083288dc64071bcdf2dd3a41abc1c7830f0bfe461fc4e7901f,0x11a3e02353c43aed0ffea3dfc859f8daf,1,0xb0df,0xb37f,1,0xa8ff,0xa8ff,1,0x197b985ae3fa8ce073e00c3d469f954fd63bfe,0xa361fc6703c177cce1f82d7a8d3f26df7a0d3c3fe,1,0xbb3f,0xc8bf,0xc70f,0xb98f,0x65e4786e1a1e07030f1384e8b883d791a8af,0x44e071e4293dc83bf89d64618bc37fa8ff,0xcb945c4ff09d6470413c49fa8ff,0xc11f,1,1,0xc3bf,1,0xb64f,1,0x59e,0x5de,0x55e]
  | 9 => #[0x44000804800e31781818041cf88108101c040f0090089c02a711089c40071a3c03370101c044f0089c02a71109dc72ff0149c02a7110a9c6193c27e0093e233cb3e,0x5998f9d8f,0x6ae,0x5983fa02f,0x60e,0x1731ebf09df,0x63e,0xedcbf0c7f,0xedcbf0cdf,0xedcbf0d3f,1,0x73e,1,0x9d8f,1,0xab1f,0xb89f,0xc61f,1,0x70e,1,0xce7f,1,1,1,1,0xa02f,1,0xadbf,0xbb3f,0xc8bf,1,0x6fe,1,1,1,1,0xb29f,0xc01f,0xcd9f,1,1,1,0x59e,0x5de,0x55e]
  | 10 => #[0x20000002000020037010809849c0c0c9f000108101c042170009008bc6022f1b8108089c4003728940090003cf020384460045e310139c0044000ee5124788039e111b3103b800440014e0600c7e00d6c00df187c4233cb3e,0xa815c147d0ae50fe0143c44f8fcf,0x6ae,0x48009e0afe4f17c9dfc0a978aef,0x60e,0x2400f059f40b3e2efcd3e177e63c3e4eefb9e049f77055f,0x2400f059f45c9ebf0c1f,0x1700d5e01f05dc5705dfd3d1ebf0c7f,0x2601abc03e023de8705dfd215ebf0cdf,0x100d5e01f05dd4bf083fd057ebf0d3f,1,0x73e,1,0x580e017799854fdb173f7401d7cccde209fe21ff3e,1,0xab1f,0xb89f,0xc61f,1,0x70e,1,0x2a6705ff393855f9c9c2afcccaeef824f89b3f,1,1,1,1,0x16037069e67d759d22ffe6802bf998dca543c2f784ff,1,0xadbf,0xbb3f,0xc8bf,1,0x925c1bbe1e38b85579c5c2abccd1e131e771bbf,1,1,1,1,0x608033f9dbab1f,0x608033f9dbb89f,0x608033f9dbc61f,1,1,1,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup6 (n : Nat) : Array Nat := match n with
  | 6 => #[0x100010000120100800500120113f80840480411e2011515b80088a6e34b80472e0106f950e2095e01df22bdf,0x240c161700fc061700fc058fcce006b802be543903b79d99c99c9ba108f,0x240c161700fc061700fc058fcce006b802be543903b79d99c99c9ba108f,0x2000040016170485c05bfcce006b802be54390aa79d99c99c9ba030f,0x2000040016170485c05bfcce006b802be54390aa79d99c99c9ba030f,0xd05f,0xd06f,0xd07f,0xd08f,0x55e,1,0x260000337d11110af991f,0x5bbf991f,0x82d3f,0x82aff,0xa2aff,0xa2b0f,0xa2aff,0x552f991f,0x260000337d11110af991f,0x4014000ee123a402e5b803e0050238de008ba5ee3803e0af892e4095e0c7c44f9914f,0x10050012b848e900b96e060238de0120af8ce1ede01f057ca8725bc153c32f9938f,0x240240df025c20c0071bc202a0f4109cc76409bf0c0f801ae00215f37195cf,0x9009029c00c00703c00c087283d042731c902ffc52be006b800857d9980f,0x1100078de000600f812e00f82be200792e01f807e013de01abc03e0e7805d799a4f,1,0x82d9f,0x849bf,0xa2b5f,0x84e1f,0xa2b5f,0x4014000ee123a402e5b81ae000502386e00059f2f0ccf00f82be44095e43fc44f983cf,0x4014004ae123a402e9002f86e011782be338787807c15f225bc4cbc32f9860f,0x240240df021c020c0070dc2007283d042731d90257f9e0f801ae003d1f371884f,0x9009015c2000f01c0017021ca0f4109cc7240b9f93abe006b800f47d98a8f,0x100000786e0000b803e04b803e0af80401e4b803e0131e01abc03e0e780cc798ccf,0x70e,0xcc3f,0xce7f,0x6ae,0x71e,0x6fe,0x60e,0x7ce,0x68e,0x63e]
  | 10 => #[0x800080000900983c00a00c0e701083049008a8800a3c00442f0005bc05f45c0071dc007498029ce016f48a8863f0015b5000b78055f91dcf,0x8151fd251ebf18df,0x8151fd251ebf18df,0xb8ff,0xd05f,0xbb9f,0xd06f,0xd07f,0xd08f,0x55e,1,1,0x2247c0e67afd4f191f,1,0x436f89cbfef8a3f921f,1,1,0x400e5fafcbf18df,0x16fbf6f24b921f,1,0x552fc5c93719d6f,1,0x42578181f245ebf145f,0x18b80d2fe7cbf169f,1,1,0x9dcf,1,0xab6f,0xab5f,1,1,0x70e,1,1,0x6ae,1,0xae0f,0xadff,1,1,1,0x60e,0x7ce,1,1]
  | 15 => #[0x2004000024400a0f03011123ca24449f03c00d700280045c00000f1a5c426b7101b9c600b600a001170027c00a218fc00dbe050008b8002c5cf81b1f,0x12abe54bc5df99a4f,0x12abe54bc5df99a4f,0x8ccf,0x400008079fa31c533ccff8ccf,0xbb9f,0xd06f,0xd07f,0xd08f,0x55e,1,1,0x997ff3c9e7f191f,0x45578d4f3215e8f269f,1,1,1,1,0x45e191e4353ce9f991f,1,1,0x2587c97f93c673c32f866f,0x1c21a9e2b7cef7d08af,0x1421a9e347cdd7d0aef,0x880d4f0fbe1e7cca79aaf,1,1,0x866f,0x88af,0x8aef,0x78e,0x8035c84dfc887d99c99a30f,1,1,1,1,1,1,1,1,0x71e,0x6fe,0x60e,0x7ce,0x68e,0x63e]
  | _ => #[]
def certGroup7 (n : Nat) : Array Nat := match n with
  | 5 => #[0x202200002660f0aa8891c0f105c0448f08888123c0a6600117000003c6722227260432222045718dc13f0093c0d370153cc001170001dd2f00045c0006f1a5f,0x44dfc3c4b3c36799c0cbc95f878f,0x44dfc3c4b3c36799c0cbc95f878f,0x8ccf,0xd05f,0xbddf,0xd07f,0xc07f,0xd08f,0x55e,0x11b8079fa3eff,1,1,0x1117e867c5032f99d7f,1,0x88af285e19371ab0f,1,1,1,1,0x1117e867c5032f99d7f,1,0x88af285e19371ab0f,1,1,0x842f,1,0x88af,1,0x8aef,0x78e,1,0xcc3f,1,0xce7f,0x6ae,1,0xb04f,1,1,1,0x7ce,0x68e,1,1,0x63e]
  | 6 => #[0x10001000011001060000b80044014004c41c0404186e101378400540e1002f8001808180022e00000784004084ae00156f80d4e1353808180001f784bf44381827e015de13f01b2f,0xa85c2711c172dc8217eb00477a69f,0xa85c2711c172dc8217eb00477a69f,0x41e0178ae00ebe34f5090fbb84979dcf,0xa93c5f2207ffac00f80357a6ff,0x12440bb84e00381d7b65ca1d3c6a780ab4f,0x114c16b8be01b81e7aa1c41cfc6af802b5f,0x8153c886f011c217c6e5380e8b8d7f801dcf,0xa2a1c880f00bc21bc6e5380e938d7f881dcf,0x55e,1,1,0x890f13b8000d6fedd4f191f,0x1b0a3e57001adf00d5e22fc5df921f,0x1b05be57009acf011de233c4b7945f,0xd8bc05708188fc9b8a6f969f,0x9015c0006b3f9e9b894798df,0xa405f,0x16c7e5729d9d9d921f,0x991f,0x921f,0x945f,0x969f,0x98df,0x30317c4e274783d7800386f,1,1,1,1,1,0x30317c1e0232b803a780038cf,0x70e,0xcc3f,0xce7f,0x6ae,1,0x71e,0x6fe,0x60e,1,0x7ce,0x68e,1,0x63e,1,1]
  | 8 => #[0x200020022200204206f00088a800a889c06670a2e4f001a80dc13f00280bc200204200017005c002a221202042020ebc081827e02278ebe104b90e01bb40069f811bcbdbcb92df,0xd8bcf3b85e22de0537d107e0fde8ff060f,0xd8bcf3b85e22de0537d107e0fde8ff060f,0xcd7c96f43cf2e6f23c1770121f42ebeeff078f,0x1544101383bfb4bcb85cf0059e3cfd0f47860f,0x1237851e3783af83dce5cfc847a31c1fbde5c2ff842f,0x225f13c672803cf1b82b7811ff245e881fbe2202ff83cf,0x43195ee1386e085e2f17fc0d3c1ff9c4f7fa45a7bcb854f,0x5106e27b81e03825f9dcfd7034f07de7a7f645a7bcb854f,0x55e,1,0x951f,1,1,1,1,1,0x100f82678fc07004cf07841e2785ce7866f,0x131a3e27217ef4163eaf06f070ee17ff6e,0x65e002001a7ee7b7dcde0b9f647af842f,0xd8c5f2abe1ff29c276f758b6f690b5e937185af,0x2a887010845c17fc2678f2f011de48fc5d79884f,0x4e40e105b85e7bc0b0f4dbb6e175ec7078f,0x8880480bbf781a9e0bf6dc2ebc2cf878f,0xc19f,0x842f,0x860f,0x88af,0x8aef,0x78e,1,0xc99f,0xcc3f,0xce7f,0x6ae,1,0xbecf,0xc10f,0xc34f,1,0x7ce,0x68e,1,0x63e,1,1]
  | 9 => #[0x40140084080fe0210602478804cee0030bbee2041970125c1f02df00007de25fc22e000155e13f0000dcf0f4151f,0xb00bc4e711c57243dd732dc40729c0729c07036f0001e7b003e00d5e2f7de5e62205a7878f,0xb00bc4e711c57243dd732dc40729c0729c07036f0001e7b003e00d5e2f7de5e62205a7878f,0x2a2ac465f1b2dc766187e49129e000a7b003e00d5e30fde5e62205a7878f,0x2a2ac465f1b2dc766187e49129e000a7b003e00d5e30fde5e62205a7878f,0x951f,0x92df,0x99ff,0x97bf,0x55e,1,0x988ef085e253cfb7bcbcc4412df,1,0x849cf,0x84c0f,0x84e2f,0x8506f,0x503af80138af,0x44a7ba2f,0x988ef085e253cfb7bcbcc4412df,0x106b400f800801ce00097ec980dbc144e7839c0147c6e80b82579c05bf449730b5ef2f0f066f,0x835a028039c02401abd9102d782878f073803af8dd0175bc701fbd25cec307bcbc88af,0x88158809023c2061f77d3f22038f01079eeeee170485c124efe1cd103f7a444054f,0x400040413e006040fbbe6c4071e020c7c2e00b8016f8c91c324a3dcd1102d7e444054f,0x200d70b5c021f77c202f081381c017023c01f003af0008b80006a782fc03722213ff,1,1,1,1,1,0xa405f,0x41a1d003e00130780028f86ff06fe023bc03e00ade62e5f1cdc9f04ff84879cc637866f,0x41a1d0040c1e01178035784bf0b7e023bc03e00ade62e5f1db9c1cbe125cc63788af,0x440a1c400c1e1070fbbeb7840f803ef32f90c1e0138c1e00a1e407dce22203f78aef,0x40000541e0000b8103eef9452f8030f078c19f983c027183c0143c6efb9b1d11016bf8e,0x445ae143809033fa81c200265f11c0131112700045c000034fc086af801b1f,0x71e,0x6fe,0x60e,0xb8cf,0x7ce,0x68e,0xb8df,0x63e,0xb8ef,0xb8ff]
  | 13 => #[0x100010000110012217001100500663780404c804804e10035060053804802de000138408cae04201205b9418014e0120007fe737009037c0c00a70304fc00005706df097e000034fc00036e,0xd82ef5380e3b82e7a4c44baef,0xd82ef5380e3b82e7a4c44baef,0x642bf989c0ff160f185e9f09fff,0x491e139230e98cf872f,0xc039f317843bf935f341e3f0151f,0x225f13d93674cfbffe,0x432226cc68f9b8ef,0x512226cc68f9b8ff,0x55e,1,1,0xdbfc004b7000bcfe3807b7f7c2dff6e,1,0xde808adc022eff8e0159e2dfc357946f,1,1,1,0x891f08178158791dc47670e670daf,1,0x2247c1ce503b1e2a709dec9e1b3f,1,0xd9880adc202efc577a0adf093ebf16af,0x400056e000177fc700d1f049ebf18ef,0x40ac16787c197c06a782fcbf0daf,1,0xa01f,1,0xadbf,0xadaf,0x10c7e23215fc9e0ff8d8f9b1f,1,0x71e,1,1,1,1,0xb05f,0xb04f,0x1111e0300e7c1e00f3ea23f6e,1,1,1,0x63e,0xc3cf,0xc3df]
  | 14 => #[0x40080008408c1e0210609201320147800c8e0053804803404e100132b8024e018b80025f800013c737009037c0c00a703075c0223dfe001a7e00003738c6f,0x14f7b7fe,0x14f7b7fe,0x7fe,0xc3af,0x878f,0xc3bf,0x8c6f,0x8a2f,0x55e,0x4c68fc37f,0x2df7c1f7b946f,1,0x2a97c33f99fbf,1,1,1,1,0x2df7c1f7b946f,1,0x2a97c33f99fbf,1,1,1,1,1,0xa01f,1,1,1,1,1,0x71e,0x6fe,0x60e,0xb62f,1,1,1,1,0x7ce,0x68e,0xb63f,0x63e,0xb64f,0xb65f]
  | _ => #[]
def certGroup8 (n : Nat) : Array Nat := match n with
  | 0 => #[0x8010810800983c04200a00e71119123c26470a9c024016f000003c20473700c5c00a7009006823c737009598029c0c1d701dc3df084bf00001a7e00006f18c6f,0x4267a3d7f7fb7fe,0x4267a3d7f7fb7fe,0x7fe,0xc3af,0x878f,0xc3bf,0x8c6f,0xc3df,0x55e,0xd0ff,0x1311de0fbc4c7ba2f,1,0x1311de0ffc4bfba2f,1,0xa09fd12febf16af,1,1,0x1311de0fbc4c7ba2f,1,0x1311de0ffc4bfba2f,1,0xa09fd12febf16af,1,1,1,0xa01f,1,0xadbf,1,1,1,0x71e,1,0x60e,0xb62f,1,0xb05f,1,1,1,0x68e,0xb63f,1,1,0x8a2f]
  | 11 => #[0x20000000a200000c0c0370000098000198bc00470dc08f0813dc0c0df030300bc2040c0004000c0170118810840000300900834f0178180fe0178181ce339b8180ee08b8181be060155e0c0df0300bc017039c017037c017039c017012cf,0x161788de02385e29d071f5f007c1b3eee0b1e1fbc504c7bcbcc4938f,0x1523841e01788e19d0bbed7007c243c3e0afe1ffc504bfbcbcc4939f,0x1617886e02f85e29d065f5f007c1b3eee0bde1e3c50bb7bcbcc4860f,0x1523840e01388e19d0afed7007c243c3e0bbe1e7c50bafbcbcc4861f,0x30323dd6b78150f,0x44be27844fa43bf,0x218277d447819ef,0x28830bd447817af,0x55e,1,1,0x2253cee569eeff150f,0x5c3278001131c3ffc3b79fc0133c492e2167ef2f37138f,0xe04a8f,1,1,0x2193c32f9bce7402f,0x469fa8ff70781ff951f,1,0x10e3e0084fc5093f939f,0x37a0464f00bbf00b866795c01c3d4ae2385ffa4c4939f,0x6cc44ae197bae78125f6766a5717c297c5df999a151f,0x200257000b3f1b9e05b7837c1a47709c207c5df999e151f,0x21bfcdc0e0e780e038445c8e2386442f808ef0269e8ff12df,1,0x2a1fc51007860f,0xcbdc0a66f00c1f123866f9fc01dbd8fe1f8cbfa4c4860f,0xcb891fc267054f77131f2f2ec7f39c27bccd7999a078f,0x8011fc012f030f77179e0e703dca4f27c1ebccd7999e078f,0x870f378b816fb0dc24063f0bc5243bc109fa0a2f,0x170c7e200167cabf861f112785c53e303e937061f,0x701137a87f,1,1,0x215fe02cfb81c5f3cbebf,0xbecf,0xc10f,0xc34f,1,0x7ce,0x68e,0x30167dd7df812cf,0x63e,0x21dbc00507a364f,0x21dfd043dfa365f]
  | 14 => #[0x200020000a70007c0825ff774427ee8aefd5fb3e,0xb89f,0xd05f,0xbb3f,0xd06f,0xbddf,0xd07f,0xc07f,0xd08f,0x55e,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | _ => #[]
def certGroup9 (n : Nat) : Array Nat := match n with
  | 3 => #[0x10001000011023078000e109021222015138814598013e10138000197a0811c983499839d00009749cdc021270008d5fd5fb3e,0x30f3d9badf,0x74397e22d4f,0xbb3f,0xd06f,0xbddf,0xd07f,0xc07f,0xd08f,0x55e,1,0x16fbe50f3946f,1,0x2a97c432f99fbf,1,0xb89f,1,1,1,0x436f8f4f361fdf191f,1,0x84af1e7e59bc917946f,1,0xb55f,0x110549ebf18ef,1,0xa01f,1,0xadaf,1,1,1,0x71e,1,0x6fe,0x60e,1,0xb04f,1,1,1,0x7ce,0x68e,1,1,0x63e]
  | 4 => #[0x8000988009981c00470039c020170084080fc0020f039c0000cbc803e00f80432e103816e0138041784fc13f00aefd5fb3e,0xb37f5fb3e,0x212fd30e,0x2c37cd8f84ff,0x425784c3f,0x1779ebf079f,0x10dfe1f47cf,0xa247ef,0xa247ff,0x55e,1,0x73e,1,0x9d7f,1,0xab1f,0xab0f,1,1,0x70e,1,0xcc3f,1,1,0x41ffebaff,1,0xa01f,1,0xadbf,0xadaf,1,1,0x71e,1,1,0xd3d67386f,1,0xb05f,0xb04f,1,1,1,0x439feb87f,0x63e,1,1]
  | 6 => #[0x100011001100133038004401401ce01200388204441e11078411e10478040400440004e1001338780408e58004a4d800040784fc13f00aefd5fb3e,0xb37f5fb3e,0x212fd30e,0x2c37cd8f84ff,0x4257e47cf,0x1779ebf079f,0x436fa47df,0xeeb88f,0xa247ff,0x55e,1,0x73e,1,0x9d7f,1,0xab1f,1,1,1,0x70e,1,0xcc3f,1,0x6ae,0x41ffebaff,1,0xa01f,1,0xadbf,1,1,1,0x71e,1,0x60e,0xd3d67386f,1,0xb05f,1,1,1,0x68e,0x439feb87f,1,1,0xeeb89f]
  | 13 => #[0x40400000000ccc0e0125112381e010b8048e1f848e0053802e0053801400be33381533830638123854e00b81be005005b85e079e34f005c00df1b7c6700619b3f,0x267f05c8187eee2d5e427c52f88fcf,0x2a2d73831f6bb36e363e271a4f,0x2a66f0fc80e3fbe6a5e1f3c3fe,0x4898e13a2ce4081e237d4f78ccf,0xbddf,0xd07f,0xc07f,0xd08f,0x55e,1,1,0x9a4f,0xb89f,0x1c60c3e1c3ec6d788cf189f37195cf,1,0xcfc21bfbe1e5e2470b2f179e6f7150f,1,0xb65f,1,1,0xa7df,0x454e00255ee703cfd7f84879fbf,0x3662bfedeb12be488227c80f8986f,0x21af5a7d67049f1b8d8f89aaf,1,1,0xf3ca0dfc597afc2abc0d7fc9884f,0xbb3f,0xa0905cf0ebf22cfd3d7d98a8f,0x2005c7039c981b3d39f98ccf,0x114f800d7781c0bbf43efd9b9f,0x197b8427852f929fea8820fc95f808af,1,0xb56f,1,1,0xb04f,1,1,1,0x7ce,0x68e,1,0x110a0bbfeb3906e7afcbf0d3f,0x63e]
  | 14 => #[0x10001000210010120070011060012213780404c804804e1003506002f802e011780005e0001380140004e10100120090102215b8804816e506005380446e000071e73700a5c0c00a7008bc0007703000088f1097e2d3f3e,0x36247c039fa4dc60bc397a2146f,0x6c167823fc0dfe832f8070fef8387a2146f,0xc86cf13fe83afd7e130df3f04ff,0x491e1398ec707de263c1f7d26ff,0xc039f13848078acf363ebf684ff,0x12f89ec9b00b856feb87f,0x1010aff136e2b7f4c2fa02f,0x142065f136e2b7f4c2fa03f,0x55e,1,1,0x4e5fe00207de263c78782fc173cde7383d7808fcf,0x98a8f135bf77067fd5fb3e,1,0x1410db8667a4ba22b1f,0x40036e1e1e10f3a22b0f,0x2e28bd1848e21380e3798e4b80100867a255f,0x1097e8ff15c6b7c6afa9389c46f070e670daf,1,1,0x1e788ce27880f0793e87a45c7946f,1,1,0x43e127ea701582df427810079b1f,1,0xa01f,0x64197edc59bc9e2f901cf89fff,0xadbf,0xadaf,1,0x4257e59acf09fa436fa01f,1,0x6fe,0x60e,0x80bc270bc2b705d9763b86f,1,0xb05f,0xb04f,1,1,1,0x18177f2a8743d36e0e7cfd7952f,0x63e,1,1]
  | _ => #[]
def certGroup10 (n : Nat) : Array Nat := match n with
  | 1 => #[0x8000808080809981c0024007100fc02f08090408103c040f00a3c022f00803c002200027008099c901dc2000400093c0a4e010b9eff09da88acf03b605fb3e,0x2977d7edbb3e,0x20f29cff487f,0xa33f5f8d9784ff,0x45e4b83bfc5ef,0x9e5f365ebf09df,0x58397ec60f,0x54a7edcbf0c7f,0x3aff6c61f,0x55e,1,0x73e,1,0x9d8f,1,0xab1f,1,1,1,0x70e,1,0xce7f,1,0x6ae,0x20f29cff3aff,1,0xa02f,1,0xadbf,1,1,1,0x6fe,1,0x60e,0x45e4b83bfb86f,1,0xb29f,1,1,1,0x63e,0x58397eb88f,1,1,0x3aff6b89f]
  | 3 => #[0x20002402402606f0007c0240240c1066a2a7f1b035bc200c00700810808011c2000719c3c60727c607030f013840400de00788066e025538058187809b805c412700808080bc523c836e,0x4807bfd5263f,0x4807bfd5263f,0x4807bfd5263f,0x6ae,0x60e,0x8aef,0xc11f,0xb39f,0x63e,1,1,1,1,1,1,1,1,0x8fbf11abe2357cda78aef,0xcbc4c77cc3ef8daf,0x4ce5683e61f7f6e,0x120938c3ef9b5f,0x1317e41275239f,0x1167e400afcd7fa33f,0x120938c3efc3df,0xcbc4c77cc3ef8daf,0x4ce5683e61f7f6e,0x120938c3ef9b5f,0x1317e41275239f,0x1167e400afcd7fa33f,0x120938c3efc3df,0x70e,0xa5ff,0xb37f,0xc0ff,0xce7f,0xa60f,0xb38f,0xc10f,0x6fe,0x884f,0x87ef,0x77e,0x59e,0x5de,0x55e]
  | 4 => #[0x20222f030081bc001f03015caa22a2a201004444401a7f0300805ef5151004f8888803545448e3123840044002e0067e61710803985c24013f37c3df0035c013f6bc171998c0f,0x26c7ce14278c0f,0x26c7ce14278c0f,0x26c7ce14278c0f,0x6ae,0x60e,0x8c0f,0x8c6f,0x8ccf,0x78e,0xd0ff,0xd0ff,1,1,1,1,1,1,0xd0ff,1,1,1,1,1,1,1,1,1,1,1,1,0x70e,0xa03f,0xadbf,0xbb3f,0xc8bf,0x9dff,0xab7f,0xb8ff,0xc67f,0x74e,0xb39f,0xb33f,0xa61f,0xa5bf,0x55e]
  | 5 => #[0x100013303378003e0120120608222220110815150028781800be1238c421f9008800b9ca000bbd3e006b86ee0110013b800177a9c67011fff,0x3043f3e,0x3043f3e,0x6ae,0xc8af,0x60e,0xcfcf,0xc11f,0xb39f,0x63e,0xd0ff,1,0x3043f3e,1,1,1,1,1,1,0x3043f3e,1,1,1,1,1,1,0x70e,0xa5ff,0xb37f,0xc0ff,0xce7f,1,1,1,1,1,0xa60f,0xb38f,0xc10f,0x6fe,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 6 => #[0x2000244440240f020091104883030304b00002cf00013888409c4be31075e4200a2b710802cf1047840acc41ff8028a9c200b3c40ee00fb1424f8001b2f,0x4840fc8af,0x4840fc8af,0xa5ff,0xc8af,0x60e,0xcfcf,0xc11f,0xb39f,0x63e,0xd0ff,0x228bddef8aef,0x45c27988f,1,1,1,1,1,0x228bddef8aef,0x45c27988f,1,1,1,1,1,0xc3cf,1,1,1,1,1,1,1,1,1,1,0xa60f,0xb38f,0xc10f,0x6fe,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 7 => #[0x4000545440048de000f8054544091e22210050010780480480016f8017c0420020f091ca22337080280093c024000b7c013e0014384421f80280095c000b7c006af8001b2f,0x22bbf5ea0a1fb7186f,0x22bbf5ea0a1fb7186f,0x6ae,0x53e133bbe2f863f97c357c905f854f,0xa60f,0xcfcf,0xc11f,0xb39f,0x63e,0x840fd42357c46afa63f,1,1,0x10fdec27c427901f,1,0x4dafd889f0f5fb715cf,0x471fc889f2b1fb7156f,0x267224f049fd7f846af8b39f,1,1,0x10fdec27c427901f,1,0x4dafd889f0f5fb715cf,0x471fc889f2b1fb7156f,0x267224f049fd7f846af8b39f,0xc3cf,1,0xa5ff,1,1,0xce7f,0xca3f,0xc8af,1,1,1,1,0xa36f,0xa30f,0x491e037a93e117fe9f0b21f,1,1,0x77e,0x59e,0x5de,0x55e]
  | 8 => #[0x4000418181801e00f8804804804fe22222210213854544827e01138d2e06007de4442228f0a882cf00047a2e0a788444ee1059e00021bc4424f8001b2f,0x25037f3e,0x25037f3e,0x6ae,0xc8af,0x60e,0xcfcf,0xd02f,0xd08f,0x63e,0x2044663f19c6755263f,1,1,0x1339d0f901f,1,1,1,1,1,1,0x1339d0f901f,1,1,1,1,0xc3cf,1,0xa5ff,0xb37f,0xc0ff,0xce7f,1,0xa03f,0xadbf,0xbb3f,0xc8bf,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 14 => #[0x10001100606010378108b2e11533002f8ccc27e0008060100bde66009f1984fc00042a2470080891c204202f1034f323818014e31b78000ee1ef801ae1b780006a790daf,0x58ce0c3f40b7cc527d1b3f,0x58ce0c3f40b7cc527d1b3f,0x150fffff0886fff87ae30abe13fc043784ff05fb6e,0xa93c15fd1e7f9be0d9eff0dc65f06df7f94e0dbeff1b3f,0x60e,0x221015fc13e0d1e1bbc3cf9857f14d0e3e6713ffe,0x220e177c13e0c5e1d3c60f9889f30afe29a593ffe,0x101ef813e04d1c5e2197ccbe18fe5f77c52bffe,0x203df00edf04d61338cbe183e9f77c52bffe,0xd0ff,0x894f74fe6661c7ffe,0x44a7add55436bf3e,1,0x1099e98fcc2a7ea1b5f,0x1099e62fcc2a7ea28df,0xcfc4cbf5015f9336f,0xcfc16bf5084f9330f,0x1879e6661c7ffe,0x1129eb75551d9f,0xb49ef,0x4267a63f30a9eff1b5f,0x426798bf30a9eff28df,0x33f132f7f815f9336f,0x33f05af7f884f9330f,0x8daf,1,0x9b5f,0xa8df,0xb65f,0xc3df,1,0xa03f,0xadbf,0xbb3f,0xc8bf,1,1,1,1,0x74e,0xb39f,0xb33f,0xa61f,0xa5bf,0x55e]
  | _ => #[]
def certGroup11 (n : Nat) : Array Nat := match n with
  | 1 => #[0x800083030301bc001f03030301ba8a8a8989c00a00a00a0ebccc1e00b801400d1e10210347804804d1e005005081e60f00fc006770819dc02677002ddc0f02dc88971def,0x12157ed87f3e,0x12157ed87f3e,0x6ae,0x60e,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,1,1,1,1,1,1,1,1,0x10f8103e6b8835786bc1af0260f,0x2a19fdd1f8fff,0x15087ef23f3e,0x107fe9271d9f,0x107fe9272b1f,0x107fe927389f,0x440437c61f,0x70e,0xcc3f,0xa5ff,0xb37f,0xc0ff,0xce7f,0x71e,0xa60f,0xb38f,0xc10f,0x6fe,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 2 => #[0x2000200040004000406f0203199fca669f000038f01b805e0000100001523805e102103b80404040c9e00110013093e07009c000406f009c2056029700059f04780de0478b7f80daf,0x115be147caefd1d9f,0x115be147caefd1d9f,0xc0ff,0x60e,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,0x40008e31f910b3fd263f,0x4412e44eb89e7d263f,1,1,1,1,1,1,0x4412e44eb89e7d263f,1,1,1,1,1,1,1,1,1,1,1,1,0x71e,0xa60f,0xb38f,0xc10f,0x6fe,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 4 => #[0x8000880080000800008111c001f0091181081388a98108103c6000400041a3f000008000081037f302102278c084089e000200020d73840050e04b8040408ae0011022b840257aa1ca870121c04871dff,0xe24a3f,0xe24a3f,0x6ae,0x60e,0x68e,0x62a8c25fa2d7f,0x2f46bfdc25fa1fff,0x41cce38fa060f,0x2038fccdc9fa066f,1,1,1,1,0x881d6f,0x882aef,0x6856fb89f,0x4c53fc61f,0x5b0f830116f,0x5d1f8fff,0x2f23f3e,1,1,1,1,0x70e,0xcc3f,1,1,1,1,0x71e,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 5 => #[0x200400040004000406f02199b9c66e71834f00060178408c1e00b8180ee01511b89e006003824f8003009c60f00fc0d708dc77001c127c001811e0780c178000daf,0x2202337ceefa5ef,0x2202337ceefa5ef,0x88021c8a872939f101a9e2117263f,0x60e,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,0x40014cc7e43f87e3f83e7d508260f,0x80017c3f2275c683bccb798c6f,0x8fff,0x73e,1,0xab1f,0xb89f,0xc61f,0x80017c3f2275c683bccb798c6f,0x8fff,0x73e,0x444f9d9f,0xab1f,0xb89f,0xc61f,1,1,0xc3cf,1,1,1,0x71e,0xa60f,0xb38f,0xc10f,0x6fe,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 6 => #[0x1000100500500503781004c181a058da40019f8017c2042040f00bc204207700903003af10505de0008f088aa9c0d7108121c04127c000eec00f8092788dbf,0x1cf914f9e6f,0x1cf914f9e6f,0xb37f,0xc10f,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,0xd0ff,0x25dbcd8f9e6f,0x144bebf210f,1,1,1,1,1,0x25dbcd8f9e6f,0x144bebf210f,1,1,1,1,1,0xae9f,1,1,1,1,1,1,1,1,1,1,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 8 => #[0x20220c0c0c06f0a11111108109c6170109c0c060b7c4be0623b844444d1e22215071e0c0d3f0027c4970899dc42a0fbc1a7e00538be9438090e024b880f800daf,0x2002ab3caf78fff,0x2002ab3caf78fff,0x6ae,0xcaef,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,0x8009198fc986755263f,1,0x840fcd87c43f8a0dbf,1,1,1,1,1,1,0x840fcd87c43f8a0dbf,1,1,1,1,1,1,0xcc3f,0xa5ff,0xb37f,0xc0ff,0xce7f,1,1,1,1,1,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 9 => #[0x100010210210223780104088d809c980898081e06067ba00044004ae111100306fe0024ca4f0028034fc0008f00821c2006773283df0159f8003ae9438090e024b880f8dcf,0x56d7ea0af,0x56d7ea0af,0x6ae,0xb38f,0xc11f,0xcfcf,0xd02f,0xd08f,0x63e,0xd0ff,1,0x2c13c847901f,0x2b6bc997901f,1,1,1,1,1,0x2c13c847901f,0x2b6bc997901f,1,1,1,1,1,1,0xa5ff,0xb37f,0xc0ff,0xce7f,0xb0ef,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 11 => #[0x40004400440040000541778090090090081388888888888103c204204205a00027080080000a837f20120102278444444089e102102d0004780000541ef9008115c222045708168001dca10fd50e543880f8ddf,0x711110799a52f,0x711110799a52f,0x6ae,0x60e,0x68e,0x41e0bb91302ee44c0bb9108ff99df,0x402e033c40bde06788497ce2f8c6f,0x83039e2125f0b81cf1106f8ccf,0x80d1f6083c40a5e1078881ff8e,0x4402ae,1,1,1,0x552fd7c927081d6f,0xbd7c927082aef,0xbd7c92708386f,0xbd7c9270845ef,0x14714fe82cfd059fa203f,0x5d1f8fff,0x2f23f3e,0x59af9d9f,0x44dfab1f,0x44dfb89f,0x44dfc61f,0x70e,0xcc3f,1,1,1,1,0x71e,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 15 => #[0x4008c000800080de0435151203f9818141ce06005de0002700010001043c2a24120c0a0e703002ef00047800081be102b012022b80140824f8001dc01f20121c04127c0006a78000daf,0xb6249ef,0xb6249ef,0xae2062fad79469fa9b1f,0x60e,0x68e,0xc553fc858fc05af8c0f,0x5e8d7fd9c8217c05af8c6f,0x107306fe1f064f571e043fd3fe,0x8049f0f83b798bff3b5e0457d3fe,0x4420e,0xd0ff,1,1,1,1,1,1,0x2253dd3f98ccf,0xb49ef,0xb4c2f,0x52ce3b314fe2d7c33e,0x9d98a7f0cbe840fc33e,0x282cfd056fed263f,0x276629fc83fd25df,0x8dbf,0x8daf,0x9b5f,0xa8df,0xb65f,0xc3df,0x71e,0xa27f,0xafff,0xbd7f,0xcaff,0xa03f,0xadbf,0xbb3f,0xc8bf,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup12 (n : Nat) : Array Nat := match n with
  | 3 => #[0x100011001100100020205de0244444404e22a2a2a040f198001680fc20020004040dfc8888089e151502278c000b41ce00020207be4404570a8115c0005a0df2843f5439424fd080daf,0x2d88183ea8d8f80daf,0x2d88183ea8d8f80daf,0x56ee1b9813e039442af805bf06b842af8055f0f82ef828cf,0x60e,0x68e,0xa83c1772055f04782ee40abe08f05dc8157c076799df,0x100b80dfe4ff804e037f93fe01cde31fc075f8c6f,0x4181dfe4ff8070783bfc9ff00bc337c072f8ccf,0x435e087f93fe02087f93fe021a7e037ff8e,0x4429e979167e82cfd096f830301a0f,0xd0ff,1,1,1,1,1,1,0x5a6cf830f,0xb49ef,0xb4c2f,0x2c843c59f9b5f,0x1107edd728df,0x1107edd7365f,0x1107edd743df,0x8dbf,0x8daf,0x9b5f,0xa8df,0xb65f,0xc3df,0x71e,0xa27f,0xafff,0xbd7f,0xcaff,0xa03f,0xadbf,0xbb3f,0xc8bf,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 7 => #[0x4000444400440044088e1413021021022781818081e30050005be005f0008800881037f021021022781818089e0050005be009f088a1c2870108103df0005be000772a21c041b7c0006af800daf,0x225821be931f8fff,0x225821be931f8fff,0x6ae,0x917c4f227c0bbc2d7bfc23bf08467e1224f,0x68e,0x220270c1f4f860fa7c202fbc0777819af,0x2202f0c7f2f863f8e7f10189e03f01a0f,0x839cdc672667fbe84df8116f,0x4071f9cdc6726649be84af811cf,0x54468fc37f,1,1,0xe3042f9ba931f901f,1,1,1,1,0x2227c48217c37f,0x2d87cccc4cf88fff,0xcbd375365f,0x5e8d1f99d9cff1d9f,0x62862f9bbfcff2b1f,0xc9c2c7dcc9e073eff389f,0x4ccc9e3067eff461f,0x8dbf,0xcc3f,0x9b5f,0xa8df,0xb65f,0xc3df,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 9 => #[0x20002200220020022a0bbc05454408409c4cc0044081e151515d0001384004004541bfa88108113c60022044f0a8ae80023c0022a0f7c08408ae0011022b8574000ee5087ea10ff4406a7880daf,0x16085ed0f0dc343e8a3798ff,0x16085ed0f0dc343e8a3798ff,0x6ae,0x254f119801c00dfd825e003801e7808af07801b7ac7f,0x68e,0x4404e0bbb302eecc0bbb08ff99df,0x402e03081e1fbc7e03081e1fbc747951a0f,0x830383af109e38bc1c5ff85c4dc71a6f,0x435e0817fec102ffd898c6679acf,0x1cc9baa8dd7998c6f,1,1,0xb042f662fe666f191f,1,1,1,1,0x9883f6085ee32fcd1e799910f,0xb042f63aa8f0f8fff,0x1c639e666f191f,0x99ffcdcf09d7f,0x9aff30a9edcf0aaff,0xd3ffcdcf0b87f,0x99ffcdcf0c5ff,0x8dbf,1,0x9b5f,0xa8df,0xb65f,0xc3df,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 11 => #[0x20000200220022002a0bbc048048048055c444444444541e102102102d810011001506fe402402a4f088888a93c204205b22002a0f7c8054ae11152b840b6d421faa1ca876d0ddf,0xb6249ef,0xb6249ef,0x6ae,0x60e,0x68e,0x618e82380e82380e8cc238ae238aecc238ae238ae23ff2f0810af,0x5e1e72f80e72f80e7cc2f89e2f89e23ff85f13c5f13d92f08110f,0x4e6e34f80e34f80e323ff89f03c9f03d989f03c9f03d92f08116f,0x388998a701ca701d98a701ca701d98a701ca701d92f0811cf,1,1,1,1,1,1,1,1,0x446790c7af,0x5433fb49ef,0x5421fb4c2f,0x6be00f801279d9f,0x6be00f80127ab1f,0x6be00f80127b89f,0x6be00f80127c61f,0x70e,0xcc3f,0x9b5f,0xa8df,0xb65f,0xc3df,0x71e,0xa27f,0xafff,0xbd7f,0xcaff,0xa03f,0xadbf,0xbb3f,0xc8bf,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 14 => #[0x1000120120100002f8003e01201201010810210210011782e01201200023adce0101000007848e3107fea2002571100053c0000870d7c002870002baf,0x4810e18fe4718c7f238c7afa45f,0x6ae,0x60e,0x44011ee394468fa8b45f,0x44011ee394468fa8b45f,0xcfcf,0xc11f,0xb39f,0x63e,1,1,0x2020270fd42357c4d3f991f,1,1,1,1,1,0x70e,1,0x10cfe927cc96f925f,0xa5ff,0xb37f,0xc0ff,0xce7f,1,0x1119e893cca97901f,0xa60f,0xb38f,0xc10f,0x6fe,1,1,1,1,1,0x10b866fa0b3f1c3e0173bd9a33f,0x9fc0d3d6e2cdefb0892f227f,0x4fe069eb708ef77b9d10b3fa27f,0x2e20039fd4468fa8b21f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 15 => #[0x2000244440003f0007c02444408f0830303b9b0000bd60008f00900009c247110803ef06006b80005eb0003b80012e10a7801ae00017ac0006a780001b7f,0x986f,0xa5ff,0x60e,0x2bf50aef,0x2bf50aef,0xcfcf,0xc11f,0xb39f,0x63e,0x908f,1,0x16fbe67125f,0x16fbe67125f,1,1,1,1,1,0x2d77c45f925f,0x2d77c45f925f,1,1,1,1,1,1,0xa60f,0xb38f,0xc10f,0x6fe,0xd0ff,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup13 (n : Nat) : Array Nat := match n with
  | 0 => #[0x1101010101010102f8003e0210210210810210210203802e012012011781be0102780404040ae2012007be042045700900c5c00005700821c4010fc090e018b8000069f80001b7f,0x986f,0x6ae,0x60e,0x422e78aef,0x422e78aef,0xcfcf,0xd02f,0xd08f,0x63e,1,1,0x1339176f991f,0x1339176f991f,1,1,1,1,0x70e,1,1,0xa5ff,0xb37f,0xc0ff,0xce7f,1,1,0xa60f,0xb38f,0xc10f,0x6fe,0xd0ff,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 3 => #[0x800001980449c0064401f0100dd606df018fc0c00ae25f0acdc24715ca36a2a7002d8acdc24715ca36a35f19c49711b8f,0x5ce0e7e1cbccc7ca60f,0x53e0e9e1cbccc7ca60f,0xa60f,0xa158fabb848f9dcf,0xa17dfa0f85af9b8f,0xcfcf,0xc11f,0xb39f,0x63e,0x46be167e217e8af7956f,1,1,0x986f,1,1,1,1,1,0x987f,1,1,1,1,1,0x153b5ea179fcf187f,0x2a76bd42f3c36f986f,0x5997a1b8f,0xa36f,0xa30f,0x5997a1b8f,1,0x84cf4d3e7ff01def,0x85bf279e133c12782b6f,0x85bf0c9e133c127838ef,0x26f37c7b27466f,0x1097e9a7cc39f81baf,0x880f231e12fc24f8292f,0x880f081e12fc24f836af,0x41e538f4257c42f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 4 => #[0x8000000900900a83d170303023c000c0c066df01b7c063f009009dc4440fbc1827e0002b00029014b8a9e09f8000ac000856f8001580011b5f,0x40436f95daf551fdf,0x4043679ddaf551fdf,0x60e,0x114c06febf551ddf,0x104c0b9ebf551b9f,0xcfcf,0xd02f,0xd08f,0x63e,0x103331f838793c14bea86e7986f,1,1,0x986f,1,1,1,1,1,0x987f,1,1,1,1,1,0x22dbcee0d7aa816f987f,0x224bcee0d7aa8297986f,0xa60f,0xb38f,0xc10f,0x6fe,1,0x298ff4c187d809dcf,0x1317fafd7580ab4f,0x459fbdc7d7580b8cf,0x23a67cf00c64f,0xa63fd3063f37009b8f,0x98bfd7057f3700a90f,0x22cfdee3057f3700b68f,0x434cc36f80c40f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 5 => #[0x400000400140140000de04224b854dc02e333000200238ccc000800fe00500000bde6e03f1980010017c66000400a2a24700800091c204202f1034f323802e14f8c0008013e3000200538437f8a9c000400a70001001b3f,0x90a265ccb7504ff34b8c2d7d1fdf,0x902221ca57504ff3438c2dfd1fdf,0x60e,0x58fe1f9101bfddc243c187997c3f187afaf848f9ddf,0x2a4f17c88173c3e169e6f197c5f189ff6b85af9b9f,0x2274fcc3efa291f,0x22aafcc3efa1b9f,0x2029fd07478b57f,0x102ffe8170b5df,1,0x9a13f,1,0x894f5abef2f7150f,1,1,1,1,0x150cfe002266317dcc62f8a891c317ccc43f9e9c19992df,0x8b7f563ef2f7151f,1,0x212fc437d0dcf338238f418fe0001c6ff49939f,0x212fc437d31bb91c6f702bfc001bfe76741939f,0xdbc2bfec8e0c3f801a22aff4455f93c7167192df,0x9c91c616ff00083f88a5f7b8452f93c72ff192df,0x24881a3c8eead222149f42f19999af,0x9b32f,0x3898fcc407a1b5f,0x3862fcc407a28df,0x1418be263d0167b38f,0x31021bd0857b32f,1,0x4fee78477f3c47bc7e3dff8000aef87ef,0x9fdcf08efe7aee1f8deee780011df878f,0x46378fc1fbc0002af9fc1b7c2b79fc1b7c9778aef,0x8fc61e3c00099f9bc1b7c2e79bc1b7c9a78a8f,1,1,1,1,0x74e,0xb39f,0xb33f,0xa61f,0xa5bf,0x55e]
  | 6 => #[0x200020c0c066f0007c04204204202027100900900a3c00a00a000fbcd0e005003b8d96e22b15bba4e004b84072e24b84497a27f,0x4307caef,0x6ae,0x60e,0xcaef,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,1,1,0x5c2f989f,1,1,1,1,1,0x70e,1,0xcc3f,0xa5ff,0xb37f,0xc0ff,0xce7f,1,0x71e,0xa60f,0xb38f,0xc10f,0x6fe,1,1,1,1,1,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 8 => #[0x40004040404040408de000f8040401e010710210607380481802078028029c402400f7c08408ae01201a780410e1004b8404040ae001438000497808223f,0x10c1e273d76fa0fff,0x6ae,0x60e,0x1970c1e4970d3c0f411f,0xc11f,0xcfcf,0xd02f,0xd08f,0x63e,1,1,1,0x1ff99cfe95cf,1,1,1,1,0x70e,0x541e4fb09df9d7f27828f925f,1,0xa5ff,0xb37f,0xc0ff,0xce7f,0x121391e3388c79d7f2783af901f,1,0xa60f,0xb38f,0xc10f,0x6fe,1,0x5d43f89c0074e21dff,0x60d7f8bc0074e22b7f,0xcaef,0x801d388675524bf,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 9 => #[0x10001100100001000010378003e012010101010101071111001100127840800080001f78000080000803af010101010102780044004ae0002000a78d0e004b8404040ee014b800257e008223f,0x10bfe1af03d6f,0x6ae,0x60e,0x4c2d7876f0c1faf5227f,0x68e,0x314317cdcd8f99bf,0x2f468fcc6ff999bf,0x10737fa91479adf,0x402ff883f37f91779a7f,1,1,1,0xb35f0b8c2e7a0fff,1,1,1,1,0x70e,0x26347d87f923f,1,0x1a407f271fdf,0x1a24bf272d5f,0x84bf97197f273adf,0x84bf972b858fbd3f,0x26347d9a78fff,1,0x3480fc2579d9f,0x34497c257ab1f,0x4257cbdc29fc257b89f,0x212be5ee3b8467bd4f,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 10 => #[0x80103030301bc08a2a2a24025f030302841c4998fc0c0df081081a7c2a24029f0303064f00f840d4e12015381848fa5c02d7202f,0x2000177f5b07923f,0x200021fdb07923f,0x60e,0xcaef,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,0x8002998fc8b705d2f55263f,1,0x40cdce4167f4637d031f8a0fff,1,1,1,1,1,1,0x403e42c3f5a2d7d031f8e0dbf,1,1,1,1,1,1,0x71e,0xa60f,0xb38f,0xc10f,0x6fe,1,1,1,1,1,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 11 => #[0x800080280280281bc093c0418181807e004fa000be049e3f0001000148a8895c024024020e3c4142e8780046c412e021023b82e0cbf813f21d9f,0x4002f7caef,0xb37f,0xc10f,0xcaef,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,0x1cf83bfb98f,0x13afeff2e9f,0x73e5f8c4fd98ff,1,1,1,1,1,0xae9f,0xa25fb3872f889b999f,1,1,1,1,1,0x25dbf4df7883999af,1,1,1,1,1,1,1,1,1,1,0xa61f,0xb39f,0xc11f,0x7ce,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 13 => #[0x10001100100020002037810888048048044e150050058300005bee700010001003af01201201478014016400016fb7c200287025c0240205700049f938912e01095fb70fff,0x1100b9e4353cb3ea0dbe67123f,0x22021be858fc9d5b7123f,0x60e,0x8820cf5139e60c3c2079e6f,0x68e,0x80fc2133c447884cf119f06f70b5c4efcc46790ef,0x540e5391039f9ffc293c54f9dbc0c7c42f999bf,0x20e6ff43c26fc44f9dc80f023c307c03c7c19bf,0x805ff107e6ff43cff23c84f009c31fc03f7b99bf,0x9e6f,1,0x2d87cccdccc2ff923f,0x953c42375244f0f1ee710ef,0x17a347e2042056769fdf,0xc50c5f377fb471799ecf,0x32700b0f7327831f875f5f871f97af,0x1333278182ef953f5f86ef97af,0x11ef8462862f9baddf,0x4a9e442be3afcc3af8923f,1,0x15c4447f6769fdf,0x4e0fae0b5c072d5f,0xb37f,0xb31f,0xa8df,0x71e,1,1,1,1,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 14 => #[0x40004040404040408c0e09381802e01071021021021782e0120120123a4d807e010100002b8804801ef8108115c02403171c800021c4010fc090e018b8c32f808223f,0x24057030d1faa0b85cf999ef,0x6ae,0x60e,0x40411e3392eeaa1f8c8f98c6f,0x400009e03390217a807c2bfd403e169e17263f,0xcfcf,0xd02f,0xd08f,0x63e,1,1,0x2066e7066f4099f46a7cc431fa101f,0x40404e1faa8cb799bc672101f,1,1,1,1,0x70e,0x987f,0x1097e87289c96bcc84f925f,0xa5ff,0xb37f,0xc0ff,0xce7f,0x988f,0x1095f4f117c8d7cc977901f,0xa60f,0xb38f,0xc10f,0x6fe,1,0xa6ff,0x9fc133c3bf8eff01003a1e195e6f008223f,0x4fe099f2f00801d0f077f261e37008223f,0x19010038801bfa243cf70a1f63a8d1798a2f,0x8dcc02ffce079b89c0073e21dff,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup14 (n : Nat) : Array Nat := match n with
  | 0 => #[0x2000220022002000020cbc0480480480481c4444444440e7102102101798e100100001878804804809e1111103a0408405e878000066e201202b8440e91017a6ec2093905afa0fff,0x220010fe6aa84bf98ff,0x6ae,0x60e,0x153821faa07dcf043f540fb9e087ea81f055f33eb8aa7998c6f,0x68e,0x12007804024fda6008049fb4c010093f68487c6479998c0f,0x200000700000804cf0105e000020133c0ad7d9c217cc6a78c6f,0x2000020000260133c0aa7805c0133c03e79d9c1ffccc6778ccf,0x80000d3f00b8c02678076f0670099e01dbccece0f3e666323f8e,1,1,0x5b0f999b98ff,0x5d1fa0fff,0xa87f3389b815fa1d7f,0x9aff3779b815fa2aff,0x1a7379b815fa387f,0x133379b815fa45ff,0x70e,0x5f3f923f,0xcc3f,1,1,1,1,0x60678fff,0x71e,1,1,1,1,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 2 => #[0x200200c0c0c06f0228a8a890097c0c0c0a177009403037c2042069f0a8900a7c0c0d770094807c206a70900a9c0d7700953c9700b5d770091b5f,0x8086df2b9b07923f,0x4042efee43cf,0x60e,0xcaef,0x68e,0xcfcf,0xd02f,0xd08f,0x63e,0xca3f,0x8965c806663f4a3f,1,0x986f,1,1,1,1,1,0x10333181eac7c32fe0dbf,1,0x5081c7ee1b5f,0x5081c7ee28df,0x5081c7ee365f,0x5081c7ee43df,0x5b078dbf,0x71e,0xa60f,0xb38f,0xc10f,0x6fe,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 4 => #[0x40040048048054de04201515120107801801401a4ddbe0151f80008000ee102103071e00a00ce71bd91dc0297081a9c2402770035dc589700b5d7711b8f,0x2d88b707fc2b7c58fd1fdf,0x102c43bbfe40c7e127c46fd1fdf,0x60e,0x16038d9d90efbe90b888fd227f,0xc11f,0xcfcf,0xd02f,0xd08f,0x63e,0xcc0f,0x23df0903c1fbf21187e3992cf,1,0x986f,0x9fdf,0xad5f,1,0x12233821d5bac39fc11f,1,0x20666293c21f8aff1a7f40afc57f8dbf,0x3860cd3d4341b7925f,0x26f27af75381bfee1b5f,0x27f19cf84f81bfee28df,0x4307876fb781bfebadf,1,0x4910c32f9dc1af551b5f,1,0xa60f,0xb38f,0xc10f,0x6fe,1,0x5c0ce435edf1fc54f203f,0x600ce285ee71fc54f2dbf,0xcaef,0xc10f,0xb99f,0xb93f,1,0x83c6a01abf001ae16bf5f524bf,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 7 => #[0x10000030050050378003e060102101203f9401465454027e680050050075e0420240e70028a9c2a013f34800158825c0240200f7c0005e4b8af00424eaf8448fa0fff,0x89077fd15bfb8347ca1fe908f,0x10bfe1cbc327872f281f3671b7f,0x10bfe1cbc327872f0cff376a90f,0x2d8f768adfd127ebf223f,0x68e,0x850f0b866785c233cd779198f,0x42bfb71cc57fc6af919ef,0x33ba50be9e125ea720bf,0x33ba1abe9e125ea720bf,1,1,1,0xe301c6347cd54fe908f,1,1,1,1,0xa0bf,0x2a2cfce4f893c2ffc44446fe0dbf,1,0x2a4fd421fbac83d5f09b5f,0x221be8567ac9d9df49db7123f,0xa5ff,0xa59f,0x4859f90df173e420353c459fa0dbf,1,0x22afe845f84af113e412bd05af8fff,0x4e0f953c65370bc97128df,0xb38f,0xb32f,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 8 => #[0x110000120120153039145445e01380018180cdce011781be01201f804804ee201207de04200df090000bc0df009480a5c54f0035c0002f037c024197d433fa89b5f,0xb19cb737c2ebe83afa5ff,0xa5ff,0x60e,0x242992f56bd0f223f,0x99c87bdf02ff9b7f,0xcfcf,0xd02f,0xd08f,0x63e,0x4050786bd44dbc3ef908f,1,0x101530fbebebc04307b7c37101f,0x986f,0x8c7af,0x8ab8f,0x8b90f,0x8c68f,0x620f98c7f,0x2abfc6af81c7371933f,0x437faf9f32798307925f,1,1,1,1,1,1,0xa60f,0xb38f,0xc10f,0x6fe,0x9fc0e7c9e2f83c7d0edfeb8c53f986f,0x50cfa60f,0x43ffab8f,0x43ffb90f,0x43ffc68f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 10 => #[0x8000008000080000001105c08024444024020e22a2a00a6e660002f091c6e02425f0800000011038f2201201027854014e0c0005e12f9c04853e0002207de024020570029c8000bc2a70090a9d80212757c232f20fff,0x44042179dc0f2dc2c3e2e161f17509fbf,0x90067fbaa163e671b7f,0x60e,0x4853e063e9f03c207f25ec5f8d7f873f,0x68e,0x150782ef879fa35fe246712cf,0x2f46bfd4ce0cfe2467132f,0x266bfe94ce0cfe2467138f,0x6aa94ce0cfe246713ef,0x60e,0xc9ef,0xb5ff15151370bfe470923f,0x4b05c1f999bcdf38fcf,0x894f3e5e6642703af1b87e3337842e799ef,0x12093e84fbcdde6e1f8cfe13b88ff998f,0x12093e819bdcde6e1f9cde13b8fbf998f,0x24466e0bbcfe1f8ccde13b967f998f,0x13384543f99be1b7f,0x12a7910ff9985ff330bbe666fdf0923f,1,1,1,1,1,0x13197ee32fcd1978dbf,0x71e,0x2671b8f,0x267290f,0x267368f,0x267440f,1,0xa27f,0xafff,0xbd7f,0xcaff,0x4cc41fe39b9f0bfe2476081b8f,0x56ce10fbeb46721cea708290f,0x15b38440f99c873a9c20df2b47f,0x1b3853e439d4e106f9469fab47f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 12 => #[0x11000010101010102303801c789c20420420407005c024024022f037c020203f1a5c0c00fbc888ee1518b880662e0a7892e18b880468f9009b5f,0x2c67247af,0x6ae,0x60e,0x90050af,0x4427a2442f,0xcfcf,0xd02f,0xd08f,0x63e,1,1,1,0x986f,1,1,1,1,0x70e,0x2a676457f,1,0xa5ff,0xb37f,0xc0ff,0xce7f,0x252f2458f,1,0xa60f,0xb38f,0xc10f,0x6fe,1,0x2270025ef,0x22700336f,0x2270040ef,0x9004e6f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 13 => #[0x100000100000101010106003824e3060601071510210203802e220120117802e8010101f8040404041801a7830300813c042040700fc024022f037c02020e700821c4010fc080e90117ac04040477a5808081b4f,0x24000f27c307d3cf99a4f,0x6ae,0x60e,0x581e61fb102afb41ff,0x220027303d5f203cfb6169e1f0b5f6b85af9b9f,0x110007aa8400d6f950c0f,0x88001d46bfc4006af950c6f,0x20e73719c9d9e9c3cf,0x101c7e73719c9d9e9b64f,0x24233c045aff9914f,0x2a19fc081aff9938f,1,0x1099ec77ccc6e1fb4c15fa100f,1,1,1,1,0x70e,0x5533198f925f,1,1,1,1,1,0x1243391ab7901f,1,1,1,1,1,1,0x4267a3af33720378f46e00f9086798ccf,0x4267962f37320378dee000f90f2798ccf,0x2c82bbd8fe1f9ee30010139e7f0c4f3f8ce78aef,0x16063787e3d300102f5e6f0caf378d178a8f,0x3438bce059f8081b7f,0x1a0b8e059f80828ff,0x3522cfc04021fd24bf,0x2702cfc0408dfd24bf,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup15 (n : Nat) : Array Nat := match n with
  | 0 => #[0x10000100110011001065e0240240240240e222222222073881081080bc9700897c200220030f1009009013c22222074081080bc97008a7c2003371009015c22074880bc97008a9d84127225c0232f20fff,0x481bdf98ff,0x6ae,0x60e,0x1339203f872f,0x68e,0x31546bfc4377a60c0f,0x2f46bfe84377a60c6f,0x266bfea84377a60ccf,0x3555421bbd338e,0x19789be78fff,0x13395bdf923f,1,0x210fd598f991f,1,1,1,1,0x70e,1,0xcc3f,1,1,1,1,1,0x71e,1,1,1,1,1,0xa27f,0xafff,0xbd7f,0xcaff,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 3 => #[0x440480404040407e006fe40e2042042042f05c02402402474185c03f008080803ce7370108115c02402771b839c020871049c020570121c0224bc0407ffa20dbf,0x24019704cf40c3ec347e863f999bf,0x6ae,0x60e,0x88021c183d0187a7ce2327e866f999bf,0x88021c183d0187a7ce2327e866f999bf,0xcfcf,0xd02f,0x989f,0x63e,1,1,0x1010178c7ea503e071186f,1,1,1,1,1,0x70e,1,0x151af8cae520c9eaafd430f925f,0xa5ff,0xb37f,0xc0ff,0xce7f,1,0x2454f183ef25081eaafc8437901f,0xa60f,0xb38f,0xc10f,0x6fe,1,1,1,1,1,0x5c0c678f9f700b841cfa27f,0x300633dae300b841cfafff,0x300133c41f983005c2000f6a238ff,0x1200384001bfa2055f4faa866f9977f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 5 => #[0x11000220120180006de46f000303038fc02a17039b008bc03f110089ce4440fbc181be0150b8218045e07380410e2093804016e02087e02007065f0100e785af923f,0xa5ef,0xb37f,0x60e,0x12ebfbd7526cf,0x12ebfbd7526cf,0xcfcf,0xd02f,0x989f,0x63e,0x9e6f,1,0x925cd33c3c7925f,0x925cd33c3c7925f,1,1,1,1,1,0x925cd47c39f925f,0x925cd47c39f925f,1,1,1,1,1,1,0xa60f,0xb38f,0xc10f,0x6fe,0x48347ca3f,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 7 => #[0x22000020202020202f01c000dfc41c00084084085e2380048048048e7380400e01f80404040ae20002007be042045700900a9cc4007039c0208710043f02438052e20038032f880222f,0xa5ef,0x6ae,0x60e,0x2213d103fa5ef,0x2213d103fa5ef,0xcfcf,0xd02f,0xd08f,0x63e,1,1,0x2bb3c3ef999ef,1,1,1,1,1,0x70e,1,0x15339bcf925f,0xa5ff,0xb37f,0xc0ff,0xce7f,1,0x12979bd7901f,0xa60f,0xb38f,0xc10f,0x6fe,1,1,1,1,1,0x4cc5ffc42f,0x4dafc09c04f622b7f,0x471fb89c04f6238ff,0x14200b7e8675323f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 8 => #[0x4400080140000400e17802ee0051510203808e022220117802e3301003809e0000100382cfa88101c03f11008bc03f180801c0c6e0200f10001000dc4010fc080e90117a40400e0cbe400093d05afa20dbf,0x12051de7f0fcc76a1d4f,0x6ae,0x60e,0x11000789e187e31fccbe078c4dfdbc133c3a799a7f,0x11000789e187e31fccbe078c4dfdbc133c3a799a7f,0x4de0bde8153ea0d3a78c0f,0x1609e8173cc2ffa4b8dbf,0x10113e92e38bca47a1ecf,0x20587d25d8a47a1f2f,1,1,0x149f91ff99c9e89cf0b8c2d7a101f,1,1,0xa22f,0xa5ef,0xa58f,0x70e,1,0x5710e5437e6632fcecc2df8124f,0x86ffc3b3e4f0bc60c76e299a7f,0x2727c5e0600b7ea10fd4337a22f,0x43e019be2f062f5087ebabf25ef,0x4ae178182e7a843f520febf258f,1,0x4b29e23efe6632fcecc4078100f,0x4497a1d9f4788e60069eff2319a7f,0x1395e2f03007ff24b8833fa22f,0xa00cdf23842f925c5bb725ef,0x2770bc061ffc92e220ffb7258f,1,1,0x9b57f,0xcebf,0xcebf,0x116bea75589df37238ce08033fa1dff,0x98d1fa151238c0429e6f8ecf0267a22f,0xa0b3f880bfe88717c829f0b3f1f86a79983f,0x26f06167d10e1dbe825f0b3f7386779983f,0x74e,0x7de,0x77e,0x989f,0x983f,0x55e]
  | 9 => #[0x800100900900fc00dfc04002e005151023f808888052e01003a08048024f80801fca204571100a5c02007490049f01005b8090e014b80400e0cbe400093d05afa20dbf,0xa22f,0x6ae,0x60e,0x21b7d12d7a22f,0x21b7d12d7a22f,0x99bf,0x9a1f,0x9a7f,0x9adf,1,1,1,0x2bb3c7e7a101f,1,1,1,1,0x70e,0x212fd1bcf925f,1,0xa23f,0xafbf,0xbd3f,0xcabf,0x212bf1bd7901f,1,0xa24f,0xafcf,0xbd4f,0xcacf,1,0x27a7c2578223f,0x212bc031fa97f,0x212bc031fb6ff,0x212bc031fc47f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 10 => #[0x220000c0c0e07005dc024024024037011c22222222237038810810801c03f1a5c00a000f7c804806e3f8444446e3f8408400e98b80021f900dcb7088dcb70801d2f221b5f,0xd0af,0x6ae,0x60e,0x90050af,0x90050af,0xcfcf,0xd02f,0xd08f,0x63e,0xc7af,0xc9ef,1,1,0xa5ef,0xb36f,0xc0ef,0xce6f,0x70e,1,1,0xa5ff,0xb37f,0xc0ff,0xce7f,1,1,0xa60f,0xb38f,0xc10f,0x6fe,0xd0ff,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 11 => #[0x2200040000200002005f00036f01380140008000806e0238084004400446e00b880404040400e01f80400004039e073808000806e01f804400446e01f804040400e07388006e3b8002178100dd202237480801c867221b5f,0xd0af,0x6ae,0x60e,0x5c2f9983f,0x5c2f9983f,0x62a8d8f99bf,0x17a35ffb71a1f,0x20e6ff4aef,0x101c7e6ff3d6f,0xc7af,0xc9ef,1,0x2de3c387a0fcf,1,1,1,1,0x70e,1,0x16f3e1bff36e,1,1,1,1,1,0x2debc497a0daf,1,1,1,1,1,0x438fa21b5f,0x438fa228df,0x54af989f,0x5b9f983f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 14 => #[0x80019bfc4001703030300dc1728a8a88dc270303001d06ff10039c0c03723c2a23723c0c0074bfc400df00dc7708dc77001c197c800127a249c67220dbf,0xd0af,0x6ae,0x60e,0x90050af,0x90050af,0x99bf,0x9a1f,0x9a7f,0x9adf,0xc7af,0xc9ef,1,1,0xa22f,0xafaf,0xbd2f,0xcaaf,0x70e,1,1,0xa23f,0xafbf,0xbd3f,0xcabf,1,1,0xa24f,0xafcf,0xbd4f,0xcacf,0xd0ff,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup16 (n : Nat) : Array Nat := match n with
  | 0 => #[0x80008028028000083c00220022002200c01700808080808083039009009001c2700280280dc0e3c0140000644004401809e01010106047804800e47801406e07de000036200c0570083015c000715c003753d17007c08721dff,0xd0ff,0x6ae,0x60e,0x68e,0x63e,0x31546bfc36fa10bf,0x2f46bfe836fa111f,0x266bfea836fa117f,0x6aaa836fa11df,1,1,1,1,1,1,1,1,0x70e,0xcc3f,0xce7f,0x9fdf,0xad5f,0xbadf,0xc85f,0x71e,0x6fe,0x9d9f,0xab1f,0xb89f,0xc61f,0x7ce,0xa4bf,0xb23f,0xbfbf,0xcd3f,0xa27f,0xafff,0xbd7f,0xcaff,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 1 => #[0x4000400004000040000482e02102102102200b88048048048801e0050050050bfe0004000448f081081123c02402448f002802ec3c000447708111dc024477002ecdc497125c4976d101f,0x124b9092795c02f3cae0179e5701d7f,0x2201a3dbff923f,0x60e,0x68e,0x63e,0x30a88819fe8d7f99df,0x2ea88819fcd7fd1a3f,0x4d51109ffd51a9f,0x5511033fd551aff,1,1,1,1,0x546f9b9a5c91721d9f,0x4dafb99a5c91722b1f,0x471f999a5c9172389f,0x6d2e48b87dfd55101f,0x23df089999c87f,0x12a789cff924f,0x124b89e27923f,1,1,1,1,0x71e,0x6fe,1,1,1,1,0x7ce,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 2 => #[0x200020000200002000020f0008800880088009005c0820022002200260f000100010001838f0600001920120120438811e2223478544c1f780000d9009015c6405701195c0274f21021c419f2100f,0x187aaa85d7990f,0x6ae,0x60e,0x116b877fd524bf,0x63e,0x302357e8d7f99df,0x2e2357cd7fd1a3f,0x4c4d6fd51a9f,0x446afd551aff,1,1,1,0x2d67c367a100f,1,1,1,1,0x70e,0x5f37924f,1,0x424f9fdf,0x424fad5f,0x424fbadf,0x41efc85f,0x605f900f,1,0x43779d9f,0x4377ab1f,0x4377b89f,0x4317c61f,1,0xa4bf,0xb23f,0xbfbf,0xcd3f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 6 => #[0x4000400080008000882e001102102102200b81278802802802c00023c4f191d0000020000248f1009009013c66404f01081083ff303a400088ee22215b8c80ae06d9b892e21cb8810ed169e1f101f,0x121cb8ee095e227c8de993aa8367990f,0x40012e24b92c46fbf7f,0x60e,0x44245e10bb840f9021c402bfc92e2161e4971248f,0x63e,0xc099ddf28d3f111e49bc367930f,0x5c4ceef94d5f88efe78367936f,0xa88a1c88a507ea8367813bf,0x226777ca88819fea836fe917f,0x4052e2a7918048aaf859f0fbe167c69f918f,1,0x12a7a951e7999b99c5f114f,1,0x150fe66e76ff01fcf,0x135fe6e676ff02d4f,0x1a737b7f81557901f,0x2666676ff0484f,1,0xbebf,1,0x543eaf88ce7183e377ccde2e095e1771b5f,0xa87d5f119d02efccdce2e095e17728df,0x62eaf8357ba8a8c5c0f3cc0e0bb9207924f,0x4cccc4e905be5007005cf3339487924f,1,0x6fe,1,1,1,1,1,0xa4bf,0xb23f,0xbfbf,0xcd3f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 9 => #[0x80008080800008000089c01f0080809990388108108101ce024024022f1fc61700fc0000200003266400dfc444440e8102101789e323853e00001b3202b8c80ae503a485e9b90810e2093905a7807c01f00dbf,0x2400120c3c447d81c36bf456fea34f,0x6ae,0x60e,0x800013c307dcd45e458fd26ff,0x100002336063a0477d526ff,0x301af08c3f3773b4b7799df,0x2e1af09a1f336fb44879a3f,0x45432e9fb2e6cb988f7d5001a7f,0x10c44bb846afd50031999cf,0x908cf2103318bee632bccfe17de67f1d9f,0xa867f5003318bee632bccfe17de67f1fdf,0x24010fd8014fe32de67f0bef33f838f9aff,0x4810e6e38496e17de67f0bef33f84df9a9f,1,1,1,1,0x70e,0x9060a95ca647ea5ea7881bf860dcf,0xaa043f5117eb542cfcec30f8e0dbf,1,1,1,1,0x482ee2207de45b7ea5eaf842e7820dcf,0x2401f068f20d1e5542cfcec4378a0dbf,1,1,1,1,0xc11f,1,1,1,1,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup17 (n : Nat) : Array Nat := match n with
  | 2 => #[0x440000404040404044e01201201201207b84084084080e70120120117a5c07e0101010192012012006fe04204074009008bd2e0e70080d9009003df0203a4045e9706f908039e4169e81f00dcf,0x48150fa69f,0x6ae,0x60e,0x1410fe0afd043f82bf410fe143cd7f896f,0x63e,0x13391dcf8c0f,0x133908ff8c6f,0x133908ff8ccf,0x99c847ff8e,0x197895179d9f,0x1339550f9fdf,1,0x1439550fa45f,1,1,1,1,0x70e,1,0xce7f,1,1,1,1,1,0x6fe,1,1,1,1,1,0xa4bf,0xb23f,0xbfbf,0xcd3f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 3 => #[0x1100001000010000101317822e30b881c00084084080e0b80048048045e73301003807e010000101383320006dea2a0741110bd0620007039c02027264000f3d40e9217a44000e06f8ec8032e200049e9cf19c81f0ddf,0x48147799bc174a46f,0x6ae,0x60e,0x88003c60f0a0f049ea822fd15045fdbd3f246f,0x190afe1f033f76faa8da78baf,0x20f05df40a9f46c3c6df8c0f,0x26f192f1f1e672043f175e970c6f,0x11b93879dc672043f181e770ccf,0xebd4373cce4087e36ff8e,1,1,0x5b0ccde0b96e0b96e3bde88661fbc3b79d990ef,0xa5ef,1,1,1,1,0x70e,0x4d86f99a3f,0x821ca10fc49fd50b3f6b831f925f,0x86ffc7b862f8d3f3335738244af9b1f,0x1530cbe1f7c63fab7c12127c25fba7df,0x1570bfe1cfd5ce09093e12fe468fa77f,0x266a28f04849f097f0f755247f,0x4c41fd35cf,0x821c41a3c377d50b3f0f843fa0ddf,0x892f47b862f8d4f3332907384af9b2f,0x91889f0b3e323cac1ce0ddf173a7ef,0x93883f0a1e520e706ef8ba468fa78f,0x4cc891e0738377c5d0f755248f,0xcebf,1,1,1,0x133330dfe1f45c7dbcd7f896f,0x206629fcccdcda78dc6176227f,0x402f78065f1d1f07802018bc3afa22f,0x2017bc032f8fd07802018bca6fa22f,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 8 => #[0x440008000d1e003f8800177802830300dc17010a8a88dce40c0c00741e90003af0601b91e1511b91e06003a480012790003cf501ba4846e92003a6e200e7910487a20dcf,0xd0af,0x6ae,0x60e,1,0x63e,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 9 => #[0x220000200002000020037051f00500500501b82e0210210211b9c804804800e820002001bac8001b7a80280dd0420423741009001d240037590003cf501ba4846e9200392c8039e44049e67220dcf,0xd0af,0x6ae,0x60e,0x19b3911cf7800baf,0xccf7f,0x5aff99cf,0x5aff9a2f,0x5aff9a8f,0x5aff9aef,0xc7af,0xc9ef,1,0x5aff9aaf,1,1,1,1,0x70e,1,0x5aff9abf,1,1,1,1,1,0x5aff9acf,1,1,1,1,1,0xca6ff,0xcb47f,0xcc1ff,0xccf7f,1,1,1,1,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup18 (n : Nat) : Array Nat := match n with
  | 4 => #[0x20002000007183c00c0a002403f03010809041030081c7f03000bd3719dc0c022b703008482e5c0ac700000800001c402019702e5c04970a5c5801df275c000353c0036e,0x1071e01f04b1f,0x1071e01f04b1f,0x1071e01f04b1f,0xd05f,0xd06f,0xd07f,0xd08f,0x8ccf,0x55e,0xd0ff,0xd0ff,1,1,1,1,1,1,0xd0ff,1,1,1,1,1,1,1,1,1,1,1,1,0x70e,0xcc3f,0xce7f,0xb55f,0x6ae,0x71e,0x6fe,0xb56f,0x60e,0x7ce,0xb57f,0x68e,0xb58f,0x63e,0x78e]
  | _ => #[]
def certGroup19 (n : Nat) : Array Nat := match n with
  | 6 => #[0x8000800008008983c00aa222403f01301090401c0020700089c0c00cfc0004e3b11438090e00131001278008ed004f950e204388021fbdc00021bc00424f9b5f,0xc09cf01abe18bd0aef9a4f,0xc09cf01abe18bd0aef9a4f,0xd05f,0x12f875fa098f7b902578b4f06b8c2785af,0xb56f,0xd07f,0xd08f,0x5de,0x55e,0x4c0044c9e0f8477a2665287f,1,1,0x980147f435e1c7c18f80fff,0x46e081e1af065f295e197c3af962f,0x40e53846af889f24fe227c287986f,1,1,1,1,0x980147f435e1c7c18f80fff,0x46e081e1af065f295e197c3af962f,0x40e53846af889f24fe227c287986f,1,1,0xb65f,1,1,1,0xb55f,0x6ae,1,1,1,0xbb3f,0x2009f28bbf378066783af0f83bf827c883ffe,0xb14f,0xb38f,1,1,0x7ce,1,1,1,1,0x59e]
  | 10 => #[0x4000400004000048041e00606012053781818048084e201201151001138014008816780009c67645644a70a8802dc4f7123c76456456a200a73dc421fc025f91b2f,0x1aa2b9e040bf3e,0x1aa2b9e040bf3e,0x6de4497f869fd28df,0x99b86df150be6cbffe,0x3227264dc775347f,0x64ec979b844fd2d9f,0x79e4979b844fd2daf,0x5de,0x55e,0x4ccc62fa44407df48880fbe37030279f,1,0x8d4f527e728197f3e,1,1,1,1,1,0x19788cde0fa6042f,0x8d4f527e6287f3e,0x1010fe243c04c7866f,0xf3d0f69d8f,0x19382ffe9d7f,0x237bc0d978ccf,0x26f3c0d978c6f,1,0x70e,0xcc3f,0xce7f,0xd05f,0xcfff,1,1,1,1,1,0x71e,0x6fe,0xd06f,0xd00f,0x7ce,0xd07f,0xd01f,0xd08f,0xd02f,0x59e]
  | _ => #[]
def certGroup20 (n : Nat) : Array Nat := match n with
  | _ => #[]
def certGroup21 (n : Nat) : Array Nat := match n with
  | 3 => #[0x8088009008a97c2a2a22b044442a0e3c1815ee94384cee2307de0ac7000880081ca872a1ca10fdee113e002127c6d78daf,0x58000406e70b8de508379418e5b926de40fde6e07015c856bdee4b3b3e,0x58000406e70b8de508379418e5b926de40fde6e07015c856bdee4b3b3e,0xd05f,0x1300000391e3f87e3f839fea604af31384e801fa001a7cdc770008df0006def72152f,0x1300000391e3f87e3f839fea604af31384e801fa001a7cdc770008df0006def72152f,0xd07f,0xd08f,0x9a6f,0x55e,1,0x4143781f5f,0x130010cde19bd130fe799fc1744431cb7101f,0x27698b7101f,0x51dfa87f,0x52ffa87f,0xa301f,1,0x401808ee2f8fe1f98e0020cde98c6f03cf0119e34fc083dfa31d00dfc41fb842f,0x2f72150f,0x130010cde22bd30fe799fc1744431cb7101f,0x544081be4380804279a232ddb8cc10bc457811c0f7d41bfbab83ff9ba03bf8daf,0x5444416e1100f842f9a32dc798cd970aef1178ee20b9ee4e0ffee04df8daf,0x46e025b987e07987e063e47fd840406e70b87e081f824e0275b904779fef,0x200202020723f1fc3f079f6038045c2e760876063b040d57a2611cf,1,0xa995c2300f014073f593904cfba2073f5718feaedf040fc101cfc836e,0xcc3f,0xce7f,0xb55f,0x6ae,0xd0ff,0x95ef,0x982f,0xa267c06cbffe,1,0x8108103df010478839fe27c1ffc804e063e620fc4e707b9de1e0b8018fe195ef,0x1111112b84013e112fe89f0a3f202f8de314fe2738bbb85ff2384187a1982f,0x56de14b881ef8dc018fd25e00500103945d3e0793e8b814e175e06cbffe,0x400011e01177e6f008a83c47f03c47f043f071ea0036fc02e011de00c3d13030f8baf,0x7ce,0xb57f,0x68e,0xb58f,0x63e,0x9acf]
  | 4 => #[0x10110011001152f8545445608888564e51381815ee83438454ee21507de0af74a2a1ca10fdee113ea127c167c176f,0x58181a47e3f87ed07085f72a197287fc8772a197287fc823bc43fa152f,0x58181a47e3f87ed07085f72a197287fc8772a197287fc823bc43fa152f,0xc87f,0x264442f09c7f0fc7f685d4f31c408710073f22638810e200e7e477090f00a9f110c711cf,0x264442f09c7f0fc7f685d4f31c408710073f22638810e200e7e477090f00a9f110c711cf,0x976f,0x952f,0x5de,0x55e,1,0x847df,0x4cc327b9c13fe8e6f8bd110c7091af,0x4dde,1,1,0x4b07a301f,0x511679acf,0x4c00800091e0fb008cc2d7c4431cc1e3d18e6a0380307c4431d00f7cc44f9836f,0x219be8eb7a611cf,0x4cc327b9c13fe8e6f8bd110c7091af,0x16051503f952e203305de13fd118de63a6e3c63783bf85c2c00ffc4c19fb81c0d3c287c152f,0x160515047840ccfe587827fa31bd19371a31bc26fc2e2513b88c2b7b8bc0cfc167c176f,0x2c20203727c03f400fda007011df361b9ce30b8fe30b81b7849f0219ff67110c7410af,0xb01c02009f00fd003f6801c15f3b0385cec10ec0c712bf193f67110c711cf,1,0x1238e510cccc27fa27c0f27d0187d64e4f81e4fa030fa8bc0c021dfc3b79fc3f1fc1cfd76e,0xcc3f,0xce7f,0xd05f,0xcfff,1,1,1,0xcf7f,0xcf7f,0x4888048252e1063061e13ff084e1b8836f9e109c37106df378c2e065e9f031f4f83cfc152f,0x488804813e00635ba1e09fe842701c2247cd084e038448f83c64709ce7054f7382a7c176f,0x9280010081c00217203cf24fe4442f23c66f0fc66f034f097e03f00c0f488863a027f8baf,0x9280900001c00217203cf09fe42f1123ce370fce37034f253e01700c0f488863a027f8baf,0x7ce,0xd07f,0xd01f,0xd08f,0xd02f,0x59e]
  | 14 => #[0x20220000200a60f0a9a893c4617039c6222044f000032f000138ce454e418ecd6e053eb801e038ec44ec408ae11102093e00a705dc01c3c0006a78000daf,0xe881f02f7ebf0fff,0xe881f02f7ebf0fff,0xb55f,0xbd7f,0xd07f,0xc01f,0xd08f,0x5de,0x55e,0x11b8079fa3eff,1,0x17429e5dbc3bfa0dbf,1,0xba14f18feff21b4f,1,0x44a7878fd3fdebf0fff,1,1,0x17429e5dbc3bfa0dbf,1,0xba14f18feff21b4f,1,0x44a7878fd3fdebf0fff,1,0x8dbf,0xb13f,0x9b4f,0xb37f,1,0xb5bf,1,0xa26f,1,1,1,1,0x7ce,0xb57f,0x68e,1,1,1,0xb58f,0x63e,0x59e]
  | _ => #[]
def certGroup22 (n : Nat) : Array Nat := match n with
  | 6 => #[0x1000100001000011001022380044004401400542e010101010603710011001513078000800180827e0001384084004ae06002b804e27804e0c3e200204a7000ab7c06a709a9c0417726ff,0x24f0320f05f833e,0x24f0320f05f833e,0x5511032fc39f,0x248993743af,0x229893743bf,0x218893743cf,0x288893743df,0x5de,0x55e,0xd0ff,1,1,1,1,1,1,1,0x4001d4fa22066f,0x133801d0f8fff,0x3802f17f3e,0x50418779d9f,0x400199f9d8f,0x2201f025c01f02f2f,0x2201f025c01f03caf,0x70e,0xcc3f,0xce7f,0x6ae,0xa7c9a8ff289f,0xa7c9a8ff361f,0x71e,0x6fe,0x60e,0x124bb40387a8af,0x124bb40387b62f,0x7ce,0x68e,0x550e7f8425fa8bf,0x550e7f8425fb63f,0x63e,0x400005e7a8cf,0x400005e7b64f,0x504004bfa8df,0x504004bfb65f,0x59e]
  | 7 => #[0x1000100020002100103780044084180044e010120131b9c401400c0e0780001c780009c000022002044f0802800a93c020c064f000a89849f00047840832e024b83e0dfe2e7c0006a78000daf,0x4cd77a226ac4f,0x4cd77a226ac4f,0x54be03f9103efa6a3aff,0x9220a1f24bb40387b62f,0x22981f7d50e7f8425fb63f,0x21881f3c00005e7b64f,0x28881f7d04004bfb65f,0x5de,0x55e,0xd0ff,0x49e00f8105f9ac4f,0x1338036e5f8f778fff,0x3802bf2fc84ff3e,0x50417e5f8ae79d9f,0x40017e5f8c0f9d8f,1,1,0x5227acaf,0x563f8fff,0x2bb3f3e,0x51af9d9f,0x52d79d8f,0x4403e04b803e0279e0bf00daf,0x4b678f0f05f833e,0xbc7f,0xbebf,0xc0ff,0xc33f,1,1,0x71e,0x6fe,0x60e,1,1,0x7ce,0x68e,1,1,0x63e,1,1,1,1,0x59e]
  | 8 => #[0x400040044000044004088e001111100500150b80c408cdd44404e07800cd43ae301780000440041e0178401400ae0106010206fe037002cf01781e1112f8be1971028078094e097e12fd025f81b2f,0x443f84bf1b9e5c54fa26ae8f,0x443f84bf1b9e5c54fa26ae8f,0x2a88208f5542e9f,0x4cdc25f876f81b904bfb5ff,0x8a7c0f19d89f03c327c2dfaebf,0x2180fbc5e0b7e12fea0f0f90af,0x14407fe07080f8baa0f1790af,0x5de,0x55e,0xd0ff,1,1,0x8d5fdb8d0578100f,1,1,0xb5ff,1,0x8010d5f1780466f802ac4f,0xb865f0020c1f41dbc9d7a189f,0x3b7312f,0x28242ebcee7155e1f1e2e8f,0x2004357c5e219be0c672e8f,0x43e317e3707c177c25fa8bf,0x43ec00d5e28d7003ef181e63f2d7f,0xc99f,0xcc3f,0xce7f,0x6ae,0x30177cae4143f0ff2fbf,0x211719b84ff4f9086faeff,0xbecf,0xc10f,0xc34f,0x24ebc3a79c602fef,0x34e2f125d17013d3f,0x7ce,0x68e,1,0x1b3a098faf1f,0x63e,0x10ede02353c00267afef,0x85af330e1e0021c7c5e7af2f,0x877f42161e836f2fff,0x42cf99871f4117f85dfaf3f,0x59e]
  | 9 => #[0x4008000800084080de0210210602138804804d1e0050034f8000800019780009c000420020e7083000c8098dc4f00181c127c0011e10010cb80052e1b94e03824f8001dc2e7c0006a78000daf,0x1613809e445d1e0bf00daf,0x1613809e445d1e0bf00daf,0xa97c07f22062f150bfb70daf,0x20009f05c208f09c21bc0542781b4f,0x40013e0b8411e063e18fc0142f81b4f,0x85dc029700064f006bde019fd3fe,0x288029700063f106bde019fd3fe,0x5de,0x55e,1,1,1,1,1,1,0x2253c8a7b2222eef,0x2253c1b7b2223c6f,0x1129ee9fe22225e7fe,0x1338009e178dbf,0x70045f3f8daf,0x504059879b5f,0x40005aaf9b4f,1,1,0x8dbf,0x8daf,0x9b5f,0x9b4f,1,1,0x71e,0x6fe,0x60e,1,1,0x7ce,0x68e,1,1,0x63e,1,1,1,1,0x59e]
  | _ => #[]
def certGroup23 (n : Nat) : Array Nat := match n with
  | 7 => #[0x20002000400044f00bc44502f1111dc00df0010001680023c8209700a5c005f44580095c840871006df000016de0df01b9f,0x9a4f,0xb55f,0xd06f,0xc9a1f078d179a4f,0xc9a1f078d179a4f,0xd07f,0xd08f,0x5de,0x55e,0x90ef,1,0x32707cc87cfe0d9e08f10ef,0x32707cc87cfe0d9e08f10ef,1,1,1,1,1,0x11a3e39fc62f9a89f,0x11a3e39fc62f9a89f,1,1,1,1,1,1,0x71e,0x6fe,0xb56f,0x60e,0x11b8079fa3eff,1,1,1,1,1,1,1,1,0x7ce,0xb57f,0x68e,0xb58f,0x63e,0x59e]
  | 10 => #[0x200020000202024f0001c6403f001c0202410070121c020b3c00009e8b812e0380ae02303a004c5eb08023908305e05b88e05380000497a581b9f,0x9a4f,0xd05f,0xd06f,0x1933fe3a3cd0f8ccf,0x1933fe3a3cd0f8ccf,0xb57f,0xd08f,0x5de,0x55e,1,1,0x5b579fcdf5956f,0x5b579fcdf5956f,0x956f,1,1,1,0x70e,1,1,1,0xce7f,0xb55f,0x6ae,1,1,1,0x6fe,0xb56f,0x60e,0x2370f4f177faf280f,0xa8ef7f86dfd07ef,1,1,1,0xa8ef7f86dfd07ef,1,1,1,1,1,1,0xb58f,0x63e,0x59e]
  | _ => #[]
def certGroup24 (n : Nat) : Array Nat := match n with
  | 2 => #[0x8010000080011103c0c0420450a2402449f02802e80028033f3b11b8ee0038ee0057b0002873924b892e24bb40006a7800281d7f,0x237029b86cf06b802be33901a7b54f,0xa9da24bc3f1fc3f02cf0aff4203c02af9a5f,0xd06f,0x66a5e206fe6f0fc828bc3678201f,0x8dc022665f0fc103f0079f974878d878201f,0xd07f,0xd08f,0x5de,0x55e,1,0x20c0193c0839785ff7005195e34fc076792cf,1,0x980008bf5bb5112efb7c9d7125f,1,1,0x1002fa05ae0231e9a37010dce672002aff,0x205c73800109bf00059e34fc0767998f,1,0x9a5f,1,0x488e07ded6f130f138217895f9b90ee0adf37163f,0x241715cc133c97f89d970b9fbc5382afd987f,1,1,1,0x246227c347a065f065f4297c01879a6f,1,1,0xb56f,0x60e,1,0x46e1287882e79074f77189ea15be1e7071eae1f203f,0x81c0524203c8287bb8c4f50f5f0f3a3ccf5f203f,1,1,1,1,0xc18b4f01abef06972302f,0x1001278002af867f7332f87e081f80b57826df,0x7ce,1,1,1,1,0x59e]
  | 14 => #[0x20002000020000260f00280088008800fc0420202007008390088009dc0040014f20800d80801d20028700004af3b1009380406a7a26f,0x4d5e,0xd05f,0xd06f,0xbd7f,0xd07f,0xc01f,0xd08f,0x5de,0x55e,0xbc73f,0xbc97f,1,0xbcbbf,1,0xbcdff,0x4d7fb59f,0x5dde,0x70e,1,0xcc3f,1,0xce7f,0xb55f,0x6ae,1,0x71e,1,0x6fe,0xb56f,0x60e,1,0xa26f,1,1,1,1,0x7ce,0xb57f,0x68e,1,1,1,0xb58f,0x63e,0x59e]
  | _ => #[]
def certGroup25 (n : Nat) : Array Nat := match n with
  | 5 => #[0x8000800008080983c00a0024022003f0108080801c020e4022047700100c5c4020204f2100d80801c0204f0121c020cbcee0143abe5438849fea1d8f,0x121bfa1ffcd979a4f,0xd05f,0xd06f,0x90df153e5f120f2f9092f8ccf,0xb57f,0xc01f,0xd08f,0x5de,0x55e,1,1,0xb901f143e6dfd3e2b8297a100f,0x367156f,0xa26f,0x508069fedc33fc367a1d8f,0x49bf9871f3285e5711c571d8f,0x101003865fedc63bbc5ef9aaf,0x70e,1,0xcb7f,0x2b67485ff30abea54fc4779fcf,1,0xb55f,0x6ae,1,0xcb8f,0x4ace87a1e30ade4553c5979d8f,1,0xb56f,0x60e,1,1,0x1420038d5f8b0f3378207a2ef,0xbd7f,0x40400e7010177ec70a1f0386e7ba6ef,0x693121e07865fa91f,1,1,1,1,1,1,0xb58f,0x63e,0x59e]
  | 6 => #[0x10001000010000110010102380140140044004802e02102101201010720120111110213801400840804ee1001010278ccae00110015b8404c0411e01135b8008e6e3b1001b30102b8ecc487a26f,0x133197f44e3c577977f,0x1548897545ebf123f,0x492225ee547ebf0fff,0x2183d15fe13c5f21f2f,0x8a7c0f431c8177d0e16fe87327f,0x41bfb2cf41381c7a11af,0x407e06df2e8163ffe111fff2fef,0x5de,0x55e,1,1,0x2d9fccbe197059e5700bc5700fff,0xa1d8f,0x547798fc137191c5700bc5701d7f,0xa0fff,0x201f02aff,0x201f0387f,0x70e,0x545f9aff,0xcc3f,0x4da7a87f,0xce7f,0xd05f,0xcfff,0x545f9aff,0x71e,0x4da7a87f,0x6fe,0xd06f,0xd00f,1,0xa26f,0x84cff,1,1,0xa1f5f,0x7ce,0xd07f,0xd01f,1,1,1,0xd08f,0xd02f,0x59e]
  | 13 => #[0x801000008001183c0c04204210a24022f0097c0a016f0803ef339102103b804888051e005150738c40167c9d8845c020fbc4049fa26f,0x2437f7497fa7df,0x961f035febf123f,0xd06f,0xbd7f,0xd07f,0xc01f,0xd08f,0x5de,0x55e,0x260273c0197a43d37395f,1,0x16cfe8f67123f,1,0x115ff441bc2cfa26f,1,1,1,1,0x1187e127d2bf82df507be65f123f,1,0x11c7f6707dfa5a785e17b42a79a7f,1,1,1,1,0x71e,1,0x6fe,0xb56f,0x60e,1,0xa26f,1,1,1,1,0x7ce,0xb57f,0x68e,1,1,1,0xb58f,0x63e,0x59e]
  | _ => #[]
def certGroup26 (n : Nat) : Array Nat := match n with
  | 0 => #[0x40080008014c1e0178544fe17802e0738004012789024f010278ce45454e00b81ce00b786de06f8541be102b30107de517125c0410fc03579bbf,0x1075f37090fdd4065ebf27df,0x431fc891fddc138d8f9a4f,0xb56f,0xbd7f,0xd07f,0xc01f,0xd08f,0x5de,0x55e,0x980074f0b5e896739bf,1,1,0x9a4f,0x2bf0fff,0x117fe2c3ec545779da23bf,0x980068f18dfa21dfc3e227ebf123f,0xc68f,1,0x2bf0dbf,0x483f88cf9b818b1f9da162f,1,0xa7df,0x260019fc4efd9c01e3c3e227ebf123f,0xc3ff,0x4c587856f137e20f3cce20be0f3c4df8dbf,0xb14f,0x4c4678a4f7f8045f99ddf3fcbf0fff,0xb38f,1,0xb5cf,1,0xa26f,0xb23f,1,0x877f0bfe0765bda0cfc544ee783bf9283f,0xaccf,0x7ce,0xb57f,0x68e,1,1,0x10efe17fc8e4093e13fd42e06178cff91aaf,0xb58f,0x63e,0x59e]
  | 3 => #[0x400800004048c1e03222108320111b804be0509f84046e06f80409e33922b2320147806e506f8405eb0123b890eaf90422e01efb420791b8f,0xb1bfd2273ece111e49fc43f974f,0x20cbc127877f2075f67055f197e16fc1979fcf,0xd06f,0x58c32fb1c19bc5cf8c9f07825fa23f,0xb57f,0xc01f,0xd08f,0x5de,0x55e,0x98304cf878217a3dd286f03af038d6799a4f,1,1,0x9a4f,0x1129eb71aff105be1df15c15fc5278fff,1,1,1,1,0x9aff,0x100fade61b5ea1e7cdd7b05986f,0xd23dcc7055fd782cf89c771fcf,0xa7df,0xbeff,1,0x48ce5ee0bfe3cbc1f7971f061e6f176f,0xcb8f,0x47df9b4f,0x6fe,0xb56f,0x60e,1,0x1129e7f105cf7ba5ee21dfdf216f,0xe5cc7f10bcf32be06f17d0f223f,0xbd7f,0x100011b9c9c2ef852f6143e0cbc1e7d7c6726ef,1,0xb39f,1,0xb5df,1,0x24701c847f0ebf0f7e6197c2ffa8ff,0x440fb5df,0xb58f,0x63e,0x59e]
  | 15 => #[0x11010000101230780c5e2043884004de038207e0001eb804807e422222478888a4002e680113ac8a4ec810e2010103385b7d99b4f,0xbdcc73dc7bbc4179fcf,0xb55f,0xd06f,0x85ef8291e167c3d7a80f,0x453e16de353d3e0785bfa8ff,0xc01f,0xd08f,0x5de,0x55e,1,1,1,0x9a4f,1,0xa1c49bfbecb8587a125ef,0x5a5e24bed70bcc5ffc51f900f,1,0xaeff,0x4dcfbdc5f7d02f7924f,1,0x425f8ebf517ff39f61b4f,1,1,0xb5bf,0x8bcf7065f21bf0f171f3f862f8dbf,1,0x330f098f3ddef729b4f,1,1,0x60e,1,0xbd7f,1,1,0x2353c2f7cdc0ebc6a7ca6ef,1,0xa7ff,0x891f0bbf2f3dd22dbc4d79f5f,1,1,1,0x8824f29de0f7e0cdfbe977f,0xb58f,1,1]
  | _ => #[]
def certGroup27 (n : Nat) : Array Nat := match n with
  | 5 => #[0x8000000808080900808080dc0004000400004024022f0108108090000083808080808028810811c200220020440240e2042007008080fc665700090099fc20240212022a26100044460df0080c9d9009c900837ca260e7111837c0202243c03e06f8c487a0fff,0x16333785e00c5b808e5b827e63ace4d63ace4279f6720fcf,0xa95c47444b9dc5371c39f,0x91dc2f444bdca70d9c3af,0x647e89384045fde8fc816bef47e40b5e32bcc80f89cf,0x22664703d880ebc3eb06fe8177ec1bfa05df169e7f19a1f,0x6104008cf87c2bbc3e29de4143d031789cf,0x407e06df2f677661c7d059fa2cef,0x5de,0x55e,0x91af,0x93ef,0xd0ff,0x2133d8bfadc1744259d8fcf,0xa87f,0x3170028300caf001abe002dbccbe038cc5879c986f,0xa1d8f,0xa1d8f,0x70e,0x54ce5e1ec2b8085cf95c2f7cae1cbe2a20f29cc711c3f1121f,1,0x12251593399039433f863f70cfe18fdc64790bd74f11b4f,0xce7f,0xd05f,0xcfff,0x919cb85ff43b8045cf9dc2f3cee1cbe0c0271dc167c2e1f873e,1,0x15122293399059e54f062f7ba9e0c5ef70a5f105bf68729b4f,0x6fe,0xd06f,0xd00f,0xd0ff,0x641a79fc020a13f50b2f872f,1,0x10515349e6c6f07c093c040467a6ef,0x4140e518deec3707c093c040b27a6ef,1,0x14c3e29f03d890f19b3f,0x406ffb5ff,0x2007437f,0x5b8f977f,0x113b267e1f032f151b39b9092f9a7f,0x45e458f891c32f0f20c7f0f88c79a1f,0xd08f,0xd02f,0x59e]
  | 10 => #[0x800880010001c0cbc181800e20751515381801679008a9c0fbc006e204f8406e51278046e22278000e2013100110003788066e204394454e221538815bec338c487a0fff,0xb280dc6f052fb3b0d9f261f3cfe35fedf174f,0xd05f,0xd06f,0xbd7f,0xd07f,0x67283c7985c16bd21e33840f9a4f,0x67283c7985c16bd21e33840f9a4f,0xa80f,0x55e,1,1,0x132019bf8227cc6f78d0f134f8641c7bcb90ef,0x9a4f,0x40e0022bf256bcfe1e9ec7211af,0x45e022be5cbcfe1e9ec7211af,1,1,0x70e,0x437fe439f,0xcc3f,1,0x99c3a7e82cfa23f,0xb55f,0x6ae,0x4497a43af,0x71e,1,0x99c3a7e82cfa24f,0xb56f,0x60e,1,0x126fe1dfc2e378257807ef378fe7872f,0x49bf877f0b82bf807ef378fe7872f,0xcaff,0xa26f,0x9b3f,0x116be3a7c73fa6ff,0xb57f,0x68e,0x99003c0cbc045fe2260def1a1e071a7f,0xd0ff,1,0x5cbf9174f,0x99cfa1b7e2719bf,0xa86f]
  | 11 => #[0x40044000040006eb10002f8181800e207515153818016790297ce60e3c006e204f8402e5801239a0000e2011538e6e2045cb994e20116fb10ececc487a0fff,0x85c66f052f4085f73702bf4afa6e057e81c3e4c40f99ef,0xcd5f,0xcd6f,0xa26f,0xcd7f,0x11b8d81b7a243c86fc58f974f,0x11b8d81b7a243c86fc58f974f,0x5de,0x55e,1,1,0x998cbfc978907889f603944be2b81c78bc522f110ef,1,0x33f09c00277ce6ff5d221fc2ffa11af,0x552fa69f,1,1,0x70e,1,0xcc3f,1,0x2471cc31c17fd04f9ba23f,0xd05f,0xcfff,1,0x71e,1,0x1178e602cfc3c827cdc37f9b4f,0xd06f,0xd00f,1,0x33f09c00c0aa3cc4fe872f,0x639789cf,1,1,1,0x4e453f801cff169e371b3f,0xd07f,0xd01f,0xd0ff,1,1,0x40c40d2f98065f487876f9a4f,0x41c4063fb805ff4878e5f99ef,0x59e]
  | 12 => #[0x200020000200002200206f0008800880280089c020202020c02020e20022002a24f00010003003ef000011002b8401400ae00f803e0099e200d70007c0d70b5c024bc0817a0fff,0x224f01c0713c2efea8a2fa0fff,0x55125dbdf923f,0x12440739d678fff,0x29f0b5d1745c870082cf917ff35cf226f,0x229f03c127c3e0b9f55cf221def,0x430411e7014b80052fd5226f,0x510809e71143840527d5227f,0x5de,0x55e,1,1,1,0x1c010507e02b3c36fa0fff,0x28b0fcd10297986f,0x20b9fcd1016f9aaf,1,1,0x70e,0x212fd1bdf923f,1,1,1,0x9b83ff8829fe83f2dc472f1f,0x5cebe790e3e83f2dc473c9f,0x212bf1be78fff,1,1,1,0x4dc1f7c31c4afd0fe738177acdf,0x173a79e1e7f90fe738177ba5f,1,1,1,0x4dccefce045c1f2b4f,0x5cc62fce045c1f38cf,0x7ce,0x68e,1,1,0x63e,1,1,1,1,0x59e]
  | 14 => #[0x20002020200002200206f000900880280089c020202017009c204204607005c0240262f037c020203f0000088015c200a000f7c00544ae00060a78401ae00938042c3e125e02127007c01f01b4f,0x6e85f7adc176da2caf,0xa81ca721c3867f0dbe247061f487869f8149c0bf123f,0x242f1dc870f753c247c02e079e90f0d4f01095e0bf0fff,0x266e673d36d05178226f,0x41ce7097e1f058f50cb9459fd19c01f01def,0x431ce0749b96e187e007001c02012be8577977f,0x512402e49b81ef89ff8817800e2093a845f99bf,0x5de,0x55e,0x92068f01178066791c0033bc0077781d8f,0xaa043f02038066791c0033bc0077781fcf,1,0xb0cf,0x1792001b859f95ce2afc3e34115e8c7227f,0x80800dc0333c8e119de0d822bc02cfa26f,1,0x17197ef041bc7878220f,0x70e,0x154dbc785efea700123f,0xcbdf,0xce7f,0x6ae,1,1,0x49366e478639ea7000fff,0xcbef,0x6fe,0x60e,1,1,0x5fe01010be493cf8e01f80d0f884f,0x508005d7b83c9f0a1f0f8d12ef8aef,0x20200353c8e70187e0d88e7f8e,0x9c007c5cfce00410e20c0f84678226f,0xc37f,0xc11f,0xc35f,0x10101abe6a4f2327f,1,0x63e,1,1,1,1,0x59e]
  | _ => #[]
def certGroup28 (n : Nat) : Array Nat := match n with
  | 0 => #[0x80080001000108080085c02020420c0204e402402640227002801a80fc000400027037c02403f00010800c8830015c0264028f001ffc0570800a1c001f100b7dff021d8029704fc0df009b8f,0x124414b881e78262f017be77123f,0x2a26a707c0d70863f0cff434fc0817923f,0x2489212bc10e33aa83cfc44174f,0x133081e4f083c7f0052f7197e64cbc4d87873f,0x8823c0f053c00177c0012eaab3802f781baf,0x10c14f9c2f7808bc7f3fc1dbcfe7fa873fc12cf,0x1442479c2ff808bcc76877f63b68747c12cf,0x5de,0x55e,1,0x228f09c8f030f00233318bf54672186f,1,0x403e8b84ccc62fb8cbf32e7e98f70fcf,0xa0919836f129ee32ff8e77bb504d793ef,0x1002330b7e1bfdc65f8d3f7b3b504cf93ef,0x2a0cb731cdda453c2e45b8152e28059e21fc0817a0fff,0x2a3731fccf0f3dc0dbc7e43f8152e28059e57fc0817a0fff,1,0x4ccc903f7a9c2efe87cfa9c0765e0dbf,1,1,1,1,1,1,0x71e,0x6fe,0x60e,0x9125c92c74ec44687af724d7facc878fff,0x242f1dc930f4032f324d7fade2234fe78fff,1,1,1,1,1,0x7ce,0x68e,0x21b7cd2762205bfd9c03743ca7000290f,0x86df74807ff6701bcc729c00017444327f,0x63e,0x4038fa483af07f84478084bf877bac7b799bf,0x201dfd201d78084bf937badbe07f8b1799bf,0x28ff24c3c9a227d0a2e877bac8df977f,0x52ce488790a2e937baed34c3f977f,0x59e]
  | 2 => #[0x800080808001080081bc00240220c00227008080805c026f08300fc03f00002cf010101f8000840ee106007de006257000300bc0df0090027c200d70007c0202df0849f010100c9e0317007c0df00901b4f,0xb0dcdf6dbdd4f2059f4d9f370fcf,0x17187eaa3b7d261c2ff9a89f,0x9235c07443cf72889c6233cd7f9e8f,0x580c2e8897f92378226f,0x8d3f543832fbdcd7526ff,0x100bfee17fcd6e0c9e76133d509d79eaf,0xa43ce17fcc1ef83ff3b7f9509cf9ebf,0x5de,0x55e,0x2c8670dc0a353c92bfa11af,0x4146a796bc1c7021af,1,0xb840f335fe5cfd032f90ef,0xa30d4f2178677f1c197c5f793ef,0x1051a9e42f0cef1a7e227c5ef93ef,1,1,0xaeff,1,0xb0df,0xb37f,0xb5bf,1,1,0x73e,0xcbef,0x6fe,0x60e,0xc7cf,0xb98f,1,1,1,0xc807d6702a7c413cc267b0cf,0x2133c9e0edee64a7c6a7a26f,0xc11f,0xc35f,1,1,0x63e,1,1,1,1,0x59e]
  | 13 => #[0x44000040000405c5e001b8c800127808005c0370103c0470dc022700fc0200f00fc8400b3dce02303a004c5e801fa5e4800127808037c07015c2f03dc20fd10487a20dbf,0xb54f,0xd05f,0xd06f,0xc9a2f378cff9a7f,0xc9a2f378cff9a7f,0x9a7f,0xd08f,0x5de,0x55e,0xacaf,0xaeef,1,1,0xafaf,0xb36f,1,0xb5af,0x70e,1,1,0xcabf,0xce7f,1,0x6ae,1,1,0xcacf,0x6fe,1,0x60e,0x22f0139f47b83e1a7ebf1a7f,1,1,0x22f0139f47b9cce4baf9d1f,1,1,1,0x22f0139f47b9cce4baf9d1f,1,0x989f,1,0x9adf,1,0x63e,1]
  | _ => #[]
def certGroup29 (n : Nat) : Array Nat := match n with
  | 0 => #[0x1100001000010004780140008000800127809c02400041222200225708080821c84001b20406f40089bd00200f4bc9007fc01f007c12f221b4f,0xd04f,0xd05f,0xd06f,0x2437c5cfb47f,0x2437c5cfb47f,0xc01f,0xd08f,0x5de,0x55e,0xc7af,0xc9ef,1,1,1,0xce6f,0xb54f,0xd0af,0x70e,1,1,1,0xce7f,0xb55f,0x6ae,1,1,1,0x6fe,0xb56f,0x60e,0x1178009c7a2383f,0x2a3bc38fa21c6f,1,1,1,0x2a3bc38fa21c6f,1,1,1,1,1,1,0xb58f,0x63e,0x59e]
  | 2 => #[0x44000040008001c5e001b88000800127808005c0b705cb7241d9000100024f2003f9401e0841e0805e5fe010093910b47a20dbf,0xd04f,0xd05f,0xd06f,0x5dd3bfd1a7f,0x5dd3bfd1a7f,0x9a7f,0xb58f,0x5de,0x55e,0xc7af,0xc9ef,1,1,0xcaaf,0xcdaf,1,0xd0af,0x70e,1,1,0xcabf,0xcdbf,1,0x6ae,1,1,0xcacf,0xcdcf,1,0x60e,0x132000197e17fdd110dbf9a7f,1,1,0x2437cc4dfcb47f,1,1,1,0x2437cc4dfcb47f,1,0x97df,1,0x9adf,1,0xb5ef,1]
  | 5 => #[0x110101010101201f80480481827e07102102327804804c16780fc0202400b710300024f01003f808cae013a78801ae00049e0200df07c257c24e00f803e01ba03bfa20dbf,0x13317803e006de8183e8c9fa189f,0xcabf,0xcacf,0x11278548e278d08e40bbe01f0b3f00f8bafa189f,0x11278548e278d08e40bbe01f0b3f00f8bafa189f,0x99bf,0x977f,0x5de,0x55e,1,1,0x42678effa299f04701d16720fff,0x1099e3bfe8af791c57177f,1,1,1,1,0x70e,1,0x5c0f941f,0xce7f,0x6ae,0xafbf,0xbd3f,1,0x5d3791df,0x6fe,0x60e,0xafcf,0xbd4f,0x862f00e7e17fc03b785ff02a1e6670666c7211df,1,1,1,1,0x5aff989f,0x5aff9adf,0xcb47f,0xcc1ff,0x63e,0xafef,0xbd6f,0xafff,0xbd7f,0x59e]
  | 9 => #[0x220000200002000400370bc0004000400a00093c04002e000200020601b808e00110011511b802e01010106003807e010002005b88014001e7807c01f04fc400d7005dc0d70b5c01b7c0400127807c01f01b4f,0x165b82ebb82d46c217d341f,0x2a5711d80df4fc16875341f,0x91dc2f19c2a71837c975341f,0xcd5347f,0xcd5347f,0x206759d9dcbc892f2228cf,0xa659d9dcbc892f2228df,0x5de,0x55e,0xc7af,0xc9ef,1,1,0xce6f,0xd0af,1,1,0x70e,1,1,0xce7f,0x6ae,1,1,1,1,0x6fe,0x60e,1,1,0x4cc65fd35ff,1,1,0x60cd7fb47f,0xc1d41ff,1,1,0x60cd7fb47f,0xc1d41ff,0x63e,1,1,1,1,0x59e]
  | 12 => #[0x10100020002001b85e0023801400127808005c09ff1d900280024f01003f940de82137a0801e9200e7804024e440c9e02019f220dbf,0xcaaf,0xcabf,0xcacf,0xcd64bdcf2fef,0xcd64bdcf2fef,0xafef,0xbd7f,0x5de,0x55e,0xc7af,0xc9ef,1,0xbd9c4caaf,0xcdaf,0xd04f,1,1,0x70e,1,0xbd9c4cabf,0xcdbf,0xd05f,1,1,1,0xbd9c4cacf,0xcdcf,0xd06f,1,1,1,1,1,0xc9c627e4e1fb977f,0x22357e53ef999bf,0x64e717be6bfc78f97df,0x2266ffe863f9a7f,1,1,0xb58f,1,1,1,1,0x59e]
  | _ => #[]
def certGroup30 (n : Nat) : Array Nat := match n with
  | 0 => #[0x4000000000804ec80480ae20120701b956e1b9000010e4445331823328507a4c3e3b36f8dbe3067e020bc03e0165e01f00fff,0xb54f,0xd05f,0xd06f,0x81c5f1a2f6384f7a7ff,0x11b87e345e167c3cfa80f,0x81c471a8f7b8be79a7f,0x8dc171a8fb38abf9a8f,0x5de,0x55e,0xacaf,0xaeef,0xb00f,0x12022be283dee325e672101f,0x49ef87cf9ba47e7a1d9f,0x2c731ef,1,0xb5af,0x70e,1,0x1b83107e497cbff9a5f,0x337485ff29fe1f7c2cfa23f,1,0xb55f,0x6ae,1,0x1b83107e497cbff9a6f,0x337485ff29fe1f7c2cfa24f,1,0xb56f,0x60e,1,1,0xa7ff,0x268fdc0e2f8c9f9b3f,1,0xa80f,1,0x23f347f,0xebd062a3c77fba7af,1,0x123b4e,0x11abf062a7ce3fb9a1f,0x2677d6e0b93878dcf,1,0x59e]
  | 6 => #[0x200000024024020000f00001110bc4004717c2000400170003037c0002093c00010e01010101202788180481be0002003f80888541bf80849c022042a70810a9c0004005728308af7f910487a20dcf,0xe8aef1b83e7ba6e15debf124f,0x81cd73dc197d6ed241ebf124f,0xa3da2b7f456feb20f,0x9995cb7082fdb893fa4bf,0xb054f0fbedc73347f,0x22a62f0acfdb8eb799cf,0xebdc1f7f456feb23f,0x5de,0x55e,0xac4f,0xaeef,0xb12f,0xb36f,0xb12f,0xb5af,1,1,0xbc7f,0xbebf,0xc0ff,0xbebf,0xc33f,1,1,0x71e,0x6fe,0x71e,0x60e,1,1,0x7ce,0xa4bf,0x68e,0x116be3e7cd0e5b82c7ac7f,0x891faf9cae5b8417b75f,0xcc6f,0x63e,1,1,0x68e,0x45af8f9f15138417ac7f,0x891faf848e178567b75f,1,1,0x59e]
  | 7 => #[0x110000101010101013178000804800e200780405e10002000b80008408ccde001201334780410e01010101920038801bf8121c0297000049c02000d6040057080010059d9866f7f910487a20dcf,0x23bbf456fed9afaf,0x76cc44febf7f,0x76cc44febf8f,0x9a1c63fc86f8a49f,0x2c10bcc44fb41ff,0x22a6bfcde7819bf,0x76cc44febfbf,0x5de,0x55e,0xacaf,0xaeef,0x5092fe30cf,0xb36f,0x50a4fa30cf,0xb5af,1,1,0x70e,1,0xce7f,1,0x6ae,0x7456fed9afbf,0xed9bd3f,1,0x6fe,1,0x60e,0x7456fed9afcf,0xed9bd4f,1,0xa4bf,1,0x131bed71c347f,0x69dce9fa4bf,1,0x63e,0x16e3982179afef,0x582179bd6f,1,0x98df6b8df4e,0x69cd44799cf,0x7456fed9afff,0xed9bd7f,0x59e]
  | 8 => #[0x80000100000808080018bc0002000040071005c027080010005c00a0004662170108009993900800003d002020202610f08001013c04440700fc02a22f00fc0200f039c4000c1640057080010037c06077098065f7f9104477a200dbf,0x170b86ebb8b0f8dc3f459afaf,0x626101e0a3e27bc317b49f,0xc4c2032f059e30fc1efb4af,0x114f89e9b91ee233e39fc441fc1b3f,0x4fe6e39b9e0e3fdf2faf,0x88bff4f8fe15be76bc56f8edf,0x18984747ba09e7b00f,0x5de,0x55e,1,1,1,0xb30f,0x3840125e7ece0397da69f,1,1,1,0x70e,0x1db0efe17fe8bcf999f,1,1,0x6ae,0x8a1f781dff31660f2edf,0x189057e207f5059fb1ff,0x1db0efe17fe8bcf99af,1,1,0x60e,0x1143ef03bfe62cc197ac9f,0x1890a1e173f5059fb20f,1,1,0x226343c6dfcf1c4f25bf,0x6503bf8800f7f9278b0fd9b3f,0x2282c7e454f856fe38da7896f,0x432a42ff87bfe38da7872f,1,1,1,1,1,1,0x2ff59cf03bfe62cc38fa8df,0x189b97b5059fb23f,0x59e]
  | 9 => #[0x8800100010000080018bc00a00a003710029c00a00170001000103030380088008a8a89bc0202020c0c04f1dff7f910487a20dcf,0xb444bdc8167f456feb1ef,0x56225eec63b456feb1ff,0x4a226ce463b456feb20f,0x2660cbc004b7b8cbf321beff221b5f,0x42182a7a231cdc73347f,0x2662f000c0f7197e66f3c3bfa20dcf,0x6225ee4463b456feb23f,0x5de,0x55e,0xc7af,0xc9ef,1,0xce6f,1,0xd0af,0xb9db168167f456feb1ef,0xb9db328167f456feb1ef,0x70e,1,0xce7f,1,0x6ae,0x53ed8bc63b456feb1ff,0x53ed99c63b456feb1ff,1,0x6fe,1,0x60e,0x147b626e463b456feb20f,0x147b661e463b456feb20f,1,0xa4bf,1,1,1,1,0x63e,0x581b7da231cdc73347f,0x581e7ca231cdc73347f,1,1,1,0x1d8b4463b456feb23f,0x1d994463b456feb23f,0x59e]
  | 11 => #[0x40000800080008000c5e00020002001b88008e002f80008002e0050050606000b808408545441c8048181806080008006e079e20004007f281bd0426f41003d24003703cf1000200049e89373fc2d70b5c32f220dbf,0xb40dc1f5985c16a3610beee121f772faf,0x158039aeb3706fa7e0b43abe123f5f2fbf,0x4a05e4bacdee1538c1be4ba9e125f4f2fcf,0x324f191c0c7d101cfd526ff,0x106370a9e8820fe8477a6ff,0xc1000c0f7197e66f7c3bfa20dbf,0x636c8001ececec32fd2fff,0x5de,0x55e,0xc7af,0xc9ef,0x4839e88497a8b1fa7c3719cd9730fcf,1,1,0xd0af,0xb48f,0xc20f,0x70e,0x486ee88c33a8b27a3c0719ca10fd76e,1,1,0x6ae,0xb49f,0xc21f,0x150afa18e433a8b2f93c2f4bc49710daf,1,1,0x60e,0xb4af,0xc22f,1,1,0x2674347c68fa7c157d108a7800baf,0xcf7f,0xcf7f,0x133b38801417ea21b5f,1,0x9839f00f80a579c347f,0xb833f00f80397bbc1ff,1,0x415f97c40025be8dc4000d6799bf,0x20c7c8e20012dee62000303ce1f99bf,0x74e,0x7de,0x59e]
  | 12 => #[0x4400000000080008000c5e0050001000238008e0007840008002e0120050606000238444085454401c404818180407e33382001b8800ae10002003f9406e38211b8e0800e39010003079e2000400573cbcb840f7f85ae16b84477807c01f00dbf,0x2c76fa6e81dfdc50fb54f,0x48e2793ed37bdb63856fb55f,0x11791e47b4deeb3b63856fb56f,0x81c5f15c297c18f91c40025bc397a22a4f,0xc8bff1bdf671ea228cf,0x81c4721c297c3bfa2481c17080348f,0x607afe9ea21b5ff,0x5de,0x55e,0xc7af,0xc9ef,0xcb0f,0xcdaf,0x3b2ee29fc77fb12f,0xd04f,1,1,0x70e,0xcb1f,0xcdbf,0x3b2ee29fc77fb13f,0xd05f,1,1,0xcb2f,0xcdcf,0x3b2ee29fc77fb14f,0xd06f,1,1,0xa55f,0xcf7f,0x40e574efe5f26ff,0x1a163f2397e4d8780096f,0x10003f82afa235cee57405f,0x34483e43b7ca6ff,0xb58f,1,1,0x9a7f,0x93c0014f220f9f3123b4e,0x46afc0c7f35ff0bf000c0f,1,1,0x59e]
  | _ => #[]
def certGroup31 (n : Nat) : Array Nat := match n with
  | 7 => #[0x801000028300fc0c16a2669f019dbc13f000059f322b8d53400080000400000e1001061e617111bc6170ad984fc0007762204fc001af00daf,0x2cb74bc2033bcd07e3f8487833f3f84879d8f,0x2cb74bc2033bcd07e3f8487833f3f84879d8f,0xb65f,0x1097ed97285df39173e637103c2ebd86e20785d79b4f,0xd06f,0xd07f,0xb58f,0xa80f,0x55e,0x8810803ef24b87bec43386e0007fe8197d86e0007fe8197c88f989cf,0x894f085f890f1830fa367e287fae,0x44a788af49bb6e0d78018f9fc247c018f8ccf,1,1,1,1,1,0x44a7842fc48796178ccf,0x44a788af49bb6e0d78018f9a4f,0x1175ea34fd4d7f866f,0x1175ea34fd4d7f88af,0x33f26af8738d7f8a2f,0x33f198f76f943f89cf,0x8baf51a7ea6bff8e,0x13197e6347cc6e195e0004370caf0003784408405e78ddf,0x9abf0c3e1d7c30f9b5f,0x9aaf10be147c42f9b5f,0x6de4d7f6f253f,0x6de333f6f325f,0x21af01b2f,1,1,1,1,1,0x71e,0xa7ef,0xb56f,0x60e,0xa7ff,0xb57f,0x68e,0x74e,0xb5ef,0xa86f]
  | 15 => #[0x800080000993c0121704bc849f000138ec4004400640404040640044004640008000167c800021c2008700821c002870002baf,0x5cf7e,0x5cf7e,0xd05f,0xd06f,0xd07f,0xd08f,0x77e,0x5de,0x55e,0xd0ff,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0x70e,0xcc3f,0xce7f,0xa7df,0xb55f,0x6ae,0x71e,0x6fe,0xa7ef,0xb56f,0x60e,0x7ce,0xa7ff,0xb57f,0x68e,0xa80f,0xb58f,0x63e,0x74e,0x7de,0x59e]
  | _ => #[]
def certGroup32 (n : Nat) : Array Nat := match n with
  | _ => #[]
def certGroup33 (n : Nat) : Array Nat := match n with
  | 4 => #[0x100200001000010000107801401401400c2e02102102103720120120131380140140016780009c687002801dc2042077009009dc00a000b3c0011e938012e104b8052e00059e000353c0006af800daf,0x303bc033e,0x303bc033e,0x36f2213af001abe00357c006af800daf,0x19078248e197b88b7d51b5f,0x320f039c0bbc25c8bfd51b5f,0x320c3c53e70739c8c7d51b5f,0x77e,0x5de,0x55e,0xd0ff,1,1,1,1,0x1674ede1703276f,0x5a0cc785c373348f,0x168181e3f03420f,0x2f8fd13fe,0x3c75521bf,0x3c75523ff,0x3c755263f,0x11f9417a7bf,0xb9c6abf4e,0x5cee3bde,0x70e,0xcc3f,0xce7f,1,1,1,0x71e,0x6fe,1,1,1,0x7ce,1,1,1,1,1,1,0x74e,0x7de,0x59e]
  | 11 => #[0x4000400004c9e005006f80842c8052e00095e76200220032020202032002200207400010000bd0f000021c2008700821c002870002baf,0x2666e1b7d037fbeff,0xd05f,0xd06f,0x13333b79081fba7f,0xd07f,0xd08f,0x77e,0x5de,0x55e,1,1,1,0x30317e1d11257a11af,0x30317e1f11257a11af,1,1,1,0x70e,0x13191e0397e86a7809a5f,1,1,0xa7df,0xb55f,0x6ae,0x13193e0393e86af801a6f,1,1,0xa7ef,0xb56f,0x60e,1,1,0xb967f227eef6f2223f,0x60b3fb1d076f22fbf,0x603f7857d076f23d3f,0x7ce,1,1,1,1,1,1,0x74e,0x7de,0x59e]
  | _ => #[]
def certGroup34 (n : Nat) : Array Nat := match n with
  | 0 => #[0x10001000010000100002f80140140044007e02102101010820120110014780140080001f79a1c002200770808081dc0220027700100053c82008700821c002870002baf,0x5cdc367807c16f089f4d113e9a3f276f,0x541e58888880abf6f03c9f03c9f03c167ede0793e0793e0782cfa99ca2217f,0x12138a22218e8065f1709c8f09c0e3c4e63a2e1391e1381c789cc7119ca61f4f,0x5cce2e00f8039fc3c81dfe1e40efe3f276f,0x112f86218e888067f2717c0dfcbe278be63a4e2f81bf97c4f17cc7099ce21f5f,0x101f818e88888069fcf0fc7f0fc7f0fcc773c3f1fc3f1fc3f31c0670f221f6f,0x77e,0x5de,0x55e,0xcbc0002393e8657999e6f,0x99c0020393e865799a0af,0x4ccf7e,0x380200393e865799a2ef,0x282000393e865799a52f,1,1,1,0x70e,0x2a888167ce3f9a77f,0xcc3f,0xce7f,1,1,1,0x1244c638e3f9a78f,0x71e,0x6fe,1,1,1,0x38020397e8657a3af,0x28200397e8657a5ef,0xc93c66f009c60f0223f,0x4717a7cf,0x4e07a76f,0x7ce,1,1,1,1,1,1,0x74e,0x7de,0x59e]
  | 9 => #[0x20002000020000200005f002802802800fc042042042104024024028f00280280681017c687002801dc2042077009009dc00a014f49c00970825c0297002baf,0x21719c22247af,0x48e331f803e040bfe4021c7c30f875f0c3e1d7c30f9b5f,0x22f19c007c17743ca00257c1f7898f07de263c1f79b5f,0x21719c22247af,0x40e338bb803e0878017452f831f14be0c7c52f9bbf,0x23719b1c801f003af1027f8417854f105e153c4179bbf,0x77e,0x5de,0x55e,1,1,0xd55287f,1,1,0x1505e171ca221f2f,0x1355e173c2222caf,0xf1c3f1c2223a2f,0x70e,0x4cc50fc57f,0xcc3f,0xce7f,1,1,1,0x4cc50fc58f,0x71e,0x6fe,1,1,1,0x3c75523ff,0x3c755263f,0x33f2221f2f,0x33f2222caf,0x33f2223a2f,0x7ce,1,1,1,1,1,1,0x74e,0x7de,0x59e]
  | 10 => #[0x10001000010000100002f8004400440044007e01010101010108100110011001278000800080001f79d000021c2008700821c002870002baf,0x4ccc62fd5287f,0x1001438450e024339125e44979108af80123f,0x40012e104b80731125e44979109d7800fff,0x1000013331000384013e00057e0028700047cf,0x100001333010057e0208f0801c0028700047cf,0x26666e2004f1001c0204f1001c0028700047cf,0x77e,0x5de,0x55e,0x32f0000d551f2f,0x2670008555216f,0xe008055523af,0xa080055525ef,0x80000555282f,1,1,1,0x70e,0xcc3f,0xce7f,0x6ae,1,1,1,0x71e,0x6fe,0x60e,1,1,1,0x7ce,0x68e,1,1,1,0x63e,1,1,1,1,1,1,0x74e,0x7de,0x59e]
  | 12 => #[0x20002020202020205f000900900900fc0202162042042044f009009009dc02020200700fc00002000057080088003df00110012b80008001be36b80410e209f80ae02438044af8223f,0x2666103c4278a623a5f,0x10243964e02870c3e04a8127c31f81c9b01dfd3607ef8124f,0x4052e28b8061ee07de02c81b3c2078dc9b01dfd3609178100f,0x22002662a40470017c3703dc1f5dd06f07673a5f,0x20e700802cf60810038090e0107fe3d3f9e10117fcf08223f,0x197920038c07e20038090e0107de3d7f08045fe10223f,0x77e,0x5de,0x55e,0x19780446a7ba5f,0x13380806a7bc9f,0x2ff00804bcf,0x508006a7c11f,0x404006a7c35f,0x21f1f4fb0bbe0f013c2701d8f,0x21f11cfb0c7e07015c2f02b0f,0x4957d234f,0x70e,0xcbdf,0xce7f,0x6ae,1,1,1,0xcbef,0x6fe,0x60e,1,1,1,0xc11f,0xc35f,1,1,1,0x63e,1,1,1,1,1,1,0x74e,0x7de,0x59e]
  | _ => #[]
def certGroup35 (n : Nat) : Array Nat := match n with
  | 1 => #[0x20002660c00f007c02402402f09c44444444270a8a8a8dbc3f18028011c25f1883df22201739454001f78028029c62103c8804ee1500a7801278025c849709dcf,0xd0ff,0xd0ff,0x6ae,0x60e,0xcf6f,0xcfcf,0xc11f,0xb39f,0x63e,1,1,1,1,1,1,1,1,0xc7ff,0xca3f,0xcfcf,0xcf6f,0xb3bf,0xc13f,0xcebf,0x70e,0x987f,0xa5ff,0xb37f,0xc0ff,0xce7f,0x988f,0xa60f,0xb38f,0xc10f,0x6fe,0xa6ff,0xb47f,0xc1ff,0xcf7f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 2 => #[0x80009111030085c084444a63f030303037c00bbe088408405e13788408401c7830028029c20b7e440840ee1021007de00a00a7082dfb01043841ae0f80025f9b5f,0x6037908f,0x6037908f,0xa5ff,0x60e,0xcf6f,0xcfcf,0xc11f,0xb39f,0x63e,0xd0ff,0x6037908f,1,1,1,1,1,1,0x6037908f,1,1,1,1,1,1,1,1,1,1,1,1,0x988f,0xa60f,0xb38f,0xc10f,0x6fe,0xa6ff,0xb47f,0xc1ff,0xcf7f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 5 => #[0x4008888818042e0422225151138181801401be3d1f804800080005e123888408401c78300280063f00020003b8408401f78028077c02970835c2d70201f,0x2c4f05cc88203c8e1197e470b39f,0x2c4f05cc88203c8e1197e470b39f,0x2a8f05ca88207c8e1197e470b39f,0x60e,0xcf6f,0xcfcf,0xc11f,0xb39f,0x63e,1,0x100f838783c614bc46af8b39f,1,1,1,1,1,1,1,0x100530bfec266614bdc65f9b59f,0x301af13c30fc9e32bf2cf7156f,0x321af03c327c1e17bf2cf722ef,0x16c32bfe26371b90b36f,0x5b1c40f8b81b90c0ef,0x24260c06e42f74b6f,1,1,1,1,1,1,0x988f,0xa60f,0xb38f,0xc10f,0x6fe,0xa6ff,0xb47f,0xc1ff,0xcf7f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 9 => #[0x22020c0c0c00f061111111109c2a2a2a31700fc667703030038f22222478545462e934b81801f79111dc2a3175c5c14f125c31750ddf,0x2c67247af,0x2c67247af,0x6ae,0x60e,0xcf6f,0xcfcf,0xd02f,0xd08f,0x63e,1,1,1,1,1,1,1,1,0x20b2f47af,0x20a6749ef,0x40127986f,0x40127a5ef,0x40127b36f,0x40127c0ef,0x40127ce6f,0x70e,0x987f,0xa5ff,0xb37f,0xc0ff,0xce7f,0x988f,0xa60f,0xb38f,0xc10f,0x6fe,0xa6ff,0xb47f,0xc1ff,0xcf7f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 12 => #[0x200020c0c0c06f0007c0420420462710090091c002802983af332b8014014011e33933933081e687002801dc767677749c00970825c0297001dcf,0xd0ff,0x6ae,0x60e,0x68e,0xcf6f,0xcfcf,0xd02f,0xd08f,0x63e,1,1,1,1,1,1,1,1,0x70e,0xcc3f,0x987f,0xa5ff,0xb37f,0xc0ff,0xce7f,0x71e,0x988f,0xa60f,0xb38f,0xc10f,0x6fe,0x989f,0xa61f,0xb39f,0xc11f,0x7ce,0xa6ff,0xb47f,0xc1ff,0xcf7f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | 14 => #[0x20002200200002000020000470007c024020c0c0270888830300fc2040c0c00ebc000040000400001bf8303039c0c0c0e703030040f300001a7e0000872221dff,0xd0ff,0x6ae,0x60e,0x68e,0xcd5526ff,0xc551b47f,0x2f46efc68f99df,0x8399cf6f,0x4071f99c1ef,0xc7ff,0xca3f,0xcc7f,1,1,1,1,1,0x70e,0xcc3f,1,1,1,1,1,0x71e,1,1,1,1,1,1,1,1,1,1,0xa6ff,0xb47f,0xc1ff,0xcf7f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup36 (n : Nat) : Array Nat := match n with
  | 11 => #[0x800018800008000080002df000f813fe1000010000100006de6726726726762000020000f3cecececd04000217a221bbf,0xd0af,0x6ae,0x60e,0x68e,0xcd5526ff,0x62a8d7f99df,0x5e8d7fd1a3f,0x4cd7fd51a9f,0xd5551aff,0xc7af,0xc9ef,0xcc2f,1,1,1,1,1,0x70e,0xcc3f,1,1,1,1,1,0x71e,1,1,1,1,1,1,1,1,1,1,0xa6ff,0xb47f,0xc1ff,0xcf7f,0x74e,0x7de,0x77e,0x59e,0x5de,0x55e]
  | _ => #[]
def certGroup37 (n : Nat) : Array Nat := match n with
  | _ => #[]
def certGroup38 (n : Nat) : Array Nat := match n with
  | 13 => #[0x4000400004cc4e060078809e010132070c3e03f199dc022007730083013c0420022a4f0090001145c0e04700000d900cdc01f0070f42043908178dcf,0x9b7f1b5eff22ef,0x9b7f1b5eff22ef,0xd05f,0xd06f,0xb57f,0xd08f,0x77e,0x5de,0x55e,0x260c32fd059fb5ff,1,1,0xc0c5f0b3e6bbc4579a3f,1,1,1,1,1,1,0xc0c5f0b3e6bbc4579a3f,1,1,1,1,0x70e,1,0xce7f,0xa7df,0xb55f,0x6ae,1,0x6fe,0xa7ef,0xb56f,0x60e,1,1,1,1,0xa80f,0xb58f,0x63e,0x74e,0x7de,0x59e]
  | _ => #[]
def certGroup39 (n : Nat) : Array Nat := match n with
  | 4 => #[0x10001000013307811e200b91e2070380050e300007de6722a2a703037c016f0002df90002b10223b804881f780004af454394a3780dbf,0x58c0c357ec68f,0x58c0c357ec68f,0xa7df,0xb56f,0xd07f,0xd08f,0x77e,0x5de,0x55e,0x4c0067fa23eff,1,1,1,1,0x5c4479f2f0b80387a0af,0x180bde4fbc2e1b84a7ab8f,1,1,1,1,1,0x5c4479f2f0b80387a0af,0x180bde4fbc2e1b84a7ab8f,1,0xa0bf,0xa3bf,0xa5ff,1,1,0xa83f,0xb14f,0xb38f,1,1,0xb5cf,0x7ce,1,1,0x68e,1,1,0x63e,0x74e,1,1]
  | 12 => #[0x100010000133910013200b801e01012070c3f06726402404f10080809013c222042a4f081009145d202033700809015ca87102df6f908049f9b3f,0x10bb74a57b65f,0x10bb74a57b65f,0xd05f,0xd06f,0xa7ff,0xb58f,0x77e,0x5de,0x55e,1,1,1,1,1,0x1099e6f0ddf29fe1727cf,0xcfc3abc4df85d67300f,1,0x1d06ffc72fcbf1f5f,0xe9fdc72fcbf219f,0x4267c71cbf2b00f,0x67e7e38d8f9252f,1,1,0x1e381a7bd9bd2f,0x70e,0xcb1f,0xcdbf,1,1,0x6ae,0xcb2f,0xcdcf,1,1,0x60e,0xa55f,1,1,0xa85f,1,1,0xb5ef,0x74e,1,1]
  | _ => #[]
def certGroup40 (n : Nat) : Array Nat := match n with
  | 2 => #[0x8000800029c001f0205bf00000bde0c0a70a8a9c0c117383000001c2000cbc7e201387e111387e108b8000069f80001b7f,0x9a4f,0xd05f,0xd06f,0xd07f,0x64d7fd26ff,0x64d7fd26ff,0xb58f,0xa80f,0x55e,0x91af,0x93ef,0x962f,1,1,0x97af,0x974f,0x9aaf,0x70e,0xcc3f,1,1,0xa7df,0xb55f,0x6ae,0x71e,1,1,0xa7ef,0xb56f,0x60e,1,1,0xa7ff,0xb57f,0x68e,0x26200337f11306e1a1e37280f,1,1,1,1,1,1,0x74e,0xb5ef,0xa86f]
  | 10 => #[0x4000400004c000041e005000784002e0210b2014b8002579d88008800c808080815c002200257000100053c0000872222bdf,0x489fbfbf,0xd05f,0xd06f,0xd07f,0xbfbf,0xd08f,0x77e,0x5de,0x55e,1,1,1,0x5b379a8f,1,1,1,1,0x70e,0xcc3f,1,0xce7f,0xa7df,0xb55f,0x6ae,0x71e,1,0x6fe,0xa7ef,0xb56f,0x60e,1,0x7ce,0xa7ff,0xb57f,0x68e,1,1,1,1,0xa80f,0xb58f,0x63e,0x74e,0x7de,0x59e]
  | 14 => #[0x1000100001300020781804e107516b82de0002d10478ec40840a404804ee00500538000b000006d44400ae5439436fa08248f,0x1227e297cb779e6f,0xb55f,0xd06f,0xd07f,0xbfbf,0xd08f,0x77e,0x5de,0x55e,0x2600024be1e4447b8cd179f2f,1,1,0xb98c5f444338db79a8f,1,1,1,1,1,1,0x2e2f7c6ff91c317c7c7e2130f,1,1,1,1,0x71e,1,0x6fe,0xa7ef,0xb56f,0x60e,1,0x7ce,0xa7ff,0xb57f,0x68e,1,1,1,1,0xa80f,0xb58f,0x63e,0x74e,0x7de,0x59e]
  | _ => #[]
def certGroup41 (n : Nat) : Array Nat := match n with
  | 8 => #[0x10500506060793e1073e0032700045c2004f1d8a8ac83037c36f0dbc2a70358a8b7c127e2e104b90446f889b7f,0x4dd7d27cf,0xa7df,0xb56f,0xd07f,0xbfbf,0xd08f,0x77e,0x5de,0x55e,0x2393c6e7ab8f,0x237bcda7a0af,1,1,0x9a4f,1,1,1,0xa0bf,1,1,0xa5ff,1,1,1,1,1,0xb38f,1,1,1,0x480fd27ff,1,0xa7ff,0xb57f,0x68e,1,0x5497827bf,0x9baf1bb4e,0x237bcfde,1,1,1,0x74e,0x7de,0x59e]
  | 14 => #[0x40004cc40041e00500500110002f8084084048208048044451e005002108b84009e343800440044011e101203b804444ee002108b84006504004400ae20438450e108b8400468f8801b7f,0x41d789cfaa0b8c1bfa21f6f,0x2a906e8287cc68f9b1ff,0x24906f81f7cc68f9b20f,0x8a41bdc81f7cc68f9b21f,0x190f9327a6ff,0x32a1fc5a79baf,0x77e,0x5de,0x55e,0x2a0fc6dfc108f,0x2a0fc6dfc12cf,0x2a0fc6dfc150f,1,0x19fa1aff974f,1,1,1,0x70e,0xcc3f,1,0xcd5f,1,1,1,0x71e,1,0xcd6f,1,1,1,1,0xcd7f,1,1,1,1,0x19f92f7ca6ff,0x64637a80f,0x64d27a7af,1,1,1,0x74e,0x7de,0x59e]
  | _ => #[]
def certGroup42 (n : Nat) : Array Nat := match n with
  | 3 => #[0x20000200037038f040abe2008753c000400713c200220713c020202f13c002e6c0200037080043f20438450e104b840024f8800246f,0xa7cf,0xd05f,0xd06f,0xd07f,0x26dbc7e195e6f26ff,0x26dbc7e195e6f26ff,0x77e,0x9a8f,0x55e,0x9f2f,0xa16f,0xa3af,1,0x2a4bf5c50f9a4f,1,0xa46f,0xa82f,0x70e,0xcc3f,0xa7df,0x9affa63850f9a5f,0xa7df,0xb55f,0x6ae,0x71e,0xa7ef,0x9affa63850f9a6f,0xa7ef,0xb56f,0x60e,0xa7ff,0x9affa63850f9a7f,0xa7ff,0xb57f,0x68e,1,0x14c9e1f3ba6ff,0x74e,1,1,0x26bfe4807a46f,0x83c00231bc6e0034df0c72211ef,0x74e,1,0x9aef]
  | 4 => #[0x8080000800008049c20004702057f002b8e9e00020538400454e010106f800530810e11438412e7f840007efa2100f,0xa46f,0xccff,0xcd0f,0xcd1f,0x11b8c2e50ff3f246f,0x11b8c2e50ff3f246f,0x77e,0x5de,0x55e,0x9f2f,0xa16f,0xa3af,1,0x19f937fcbba46f,1,0xa7cf,0xa76f,0x70e,0xcc3f,1,0x27306227cfefa47f,1,0xd05f,0xcfff,0x71e,1,0x27306227cfefa48f,1,0xd06f,0xd00f,1,0x27306227cfefa49f,1,0xd07f,0xd01f,1,0x8b4f3a5ee01726ff,1,1,1,0x2066a3e05a7a98f,0x20e32be05a7b70f,1,1,0x59e]
  | _ => #[]
def certGroup43 (n : Nat) : Array Nat := match n with
  | 0 => #[0x4000040000400004000040012e000238000800080008007e001100110011080101010101013f840044004400ae3a1000085e4019708865c20397080295f,0x1697b9102ffd526af,0xacbdc990f5526bf,0x94bdd890f5526cf,0x8cd9c890f5526df,0x4ccc62fd5287f,0xcbdc8890f5526ff,0x77e,0x5de,0x55e,0xc7af,0xc9ef,0xcc2f,0xb699c2247af,0xd0af,1,1,1,0x70e,0xcc3f,0xae99c26457f,0x6ae,1,1,1,0x71e,0x9699c62458f,0x60e,1,1,1,0x23a66c722459f,0x68e,1,1,1,0x4400069fd5286f,1,1,1,1,1,1,0x74e,0x7de,0x59e]
  | _ => #[]
def certGroup44 (n : Nat) : Array Nat := match n with
  | 8 => #[0x4008ccc1e014781c49e10789e05380004127800013c665703010827c2a24029f03028037c016f001dc687010829c2402a7028037c016f0025d6f2261b7f,0x6037908f,0x5abf9b7f,0xec40f,0xec41f,0xec42f,0xcf7f,0x77e,0x5de,0x55e,0x908f,0x93ef,0x962f,0x986f,1,1,1,1,0xa17f,0xa3bf,0xa5ff,1,1,1,1,0x71e,0x6fe,1,1,1,1,0x7ce,1,1,1,1,1,1,1,1,0xa6ff,0xb47f,0xc1ff,0x74e,0x7de,0x59e]
  | _ => #[]
def sampleCert (n : Nat) : Array Nat := match n / 16 with
  | 0 => certGroup0 (n % 16)
  | 1 => certGroup1 (n % 16)
  | 2 => certGroup2 (n % 16)
  | 3 => certGroup3 (n % 16)
  | 4 => certGroup4 (n % 16)
  | 5 => certGroup5 (n % 16)
  | 6 => certGroup6 (n % 16)
  | 7 => certGroup7 (n % 16)
  | 8 => certGroup8 (n % 16)
  | 9 => certGroup9 (n % 16)
  | 10 => certGroup10 (n % 16)
  | 11 => certGroup11 (n % 16)
  | 12 => certGroup12 (n % 16)
  | 13 => certGroup13 (n % 16)
  | 14 => certGroup14 (n % 16)
  | 15 => certGroup15 (n % 16)
  | 16 => certGroup16 (n % 16)
  | 17 => certGroup17 (n % 16)
  | 18 => certGroup18 (n % 16)
  | 19 => certGroup19 (n % 16)
  | 20 => certGroup20 (n % 16)
  | 21 => certGroup21 (n % 16)
  | 22 => certGroup22 (n % 16)
  | 23 => certGroup23 (n % 16)
  | 24 => certGroup24 (n % 16)
  | 25 => certGroup25 (n % 16)
  | 26 => certGroup26 (n % 16)
  | 27 => certGroup27 (n % 16)
  | 28 => certGroup28 (n % 16)
  | 29 => certGroup29 (n % 16)
  | 30 => certGroup30 (n % 16)
  | 31 => certGroup31 (n % 16)
  | 32 => certGroup32 (n % 16)
  | 33 => certGroup33 (n % 16)
  | 34 => certGroup34 (n % 16)
  | 35 => certGroup35 (n % 16)
  | 36 => certGroup36 (n % 16)
  | 37 => certGroup37 (n % 16)
  | 38 => certGroup38 (n % 16)
  | 39 => certGroup39 (n % 16)
  | 40 => certGroup40 (n % 16)
  | 41 => certGroup41 (n % 16)
  | 42 => certGroup42 (n % 16)
  | 43 => certGroup43 (n % 16)
  | 44 => certGroup44 (n % 16)
  | _ => #[]

abbrev codeA := HammingOrbit.repA
abbrev codeB := HammingOrbit.repB

def sampleOK (i : Nat) : Bool :=
  if HammingSwap.retainedClass false i then
    checkOutcome (checkedAnswer gapTable chunkTable (keyAt (HammingPalettes.palette (codeA i))
      (HammingPalettes.palette (codeB i))) weightAt maskColumns (sampleCert i))
  else true

def groupOK (b : Nat) : Bool := (List.range (min 8 (715 - 8*b))).all (fun j => sampleOK (8*b+j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited0 : groupOK 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited1 : groupOK 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited2 : groupOK 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited3 : groupOK 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited4 : groupOK 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited5 : groupOK 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited6 : groupOK 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited7 : groupOK 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited8 : groupOK 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited9 : groupOK 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited10 : groupOK 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited11 : groupOK 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited12 : groupOK 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited13 : groupOK 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited14 : groupOK 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited15 : groupOK 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited16 : groupOK 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited17 : groupOK 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited18 : groupOK 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited19 : groupOK 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited20 : groupOK 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited21 : groupOK 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited22 : groupOK 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited23 : groupOK 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited24 : groupOK 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited25 : groupOK 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited26 : groupOK 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited27 : groupOK 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited28 : groupOK 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited29 : groupOK 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited30 : groupOK 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited31 : groupOK 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited32 : groupOK 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited33 : groupOK 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited34 : groupOK 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited35 : groupOK 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited36 : groupOK 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited37 : groupOK 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited38 : groupOK 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited39 : groupOK 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited40 : groupOK 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited41 : groupOK 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited42 : groupOK 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited43 : groupOK 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited44 : groupOK 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited45 : groupOK 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited46 : groupOK 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited47 : groupOK 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited48 : groupOK 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited49 : groupOK 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited50 : groupOK 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited51 : groupOK 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited52 : groupOK 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited53 : groupOK 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited54 : groupOK 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited55 : groupOK 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited56 : groupOK 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited57 : groupOK 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited58 : groupOK 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited59 : groupOK 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited60 : groupOK 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited61 : groupOK 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited62 : groupOK 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited63 : groupOK 63 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited64 : groupOK 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited65 : groupOK 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited66 : groupOK 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited67 : groupOK 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited68 : groupOK 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited69 : groupOK 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited70 : groupOK 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited71 : groupOK 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited72 : groupOK 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited73 : groupOK 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited74 : groupOK 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited75 : groupOK 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited76 : groupOK 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited77 : groupOK 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited78 : groupOK 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited79 : groupOK 79 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited80 : groupOK 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited81 : groupOK 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited82 : groupOK 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited83 : groupOK 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited84 : groupOK 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited85 : groupOK 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited86 : groupOK 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited87 : groupOK 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited88 : groupOK 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem audited89 : groupOK 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem all_groups : ∀ n : Nat, n < 90 → groupOK n = true
  | 0, _ => audited0
  | 1, _ => audited1
  | 2, _ => audited2
  | 3, _ => audited3
  | 4, _ => audited4
  | 5, _ => audited5
  | 6, _ => audited6
  | 7, _ => audited7
  | 8, _ => audited8
  | 9, _ => audited9
  | 10, _ => audited10
  | 11, _ => audited11
  | 12, _ => audited12
  | 13, _ => audited13
  | 14, _ => audited14
  | 15, _ => audited15
  | 16, _ => audited16
  | 17, _ => audited17
  | 18, _ => audited18
  | 19, _ => audited19
  | 20, _ => audited20
  | 21, _ => audited21
  | 22, _ => audited22
  | 23, _ => audited23
  | 24, _ => audited24
  | 25, _ => audited25
  | 26, _ => audited26
  | 27, _ => audited27
  | 28, _ => audited28
  | 29, _ => audited29
  | 30, _ => audited30
  | 31, _ => audited31
  | 32, _ => audited32
  | 33, _ => audited33
  | 34, _ => audited34
  | 35, _ => audited35
  | 36, _ => audited36
  | 37, _ => audited37
  | 38, _ => audited38
  | 39, _ => audited39
  | 40, _ => audited40
  | 41, _ => audited41
  | 42, _ => audited42
  | 43, _ => audited43
  | 44, _ => audited44
  | 45, _ => audited45
  | 46, _ => audited46
  | 47, _ => audited47
  | 48, _ => audited48
  | 49, _ => audited49
  | 50, _ => audited50
  | 51, _ => audited51
  | 52, _ => audited52
  | 53, _ => audited53
  | 54, _ => audited54
  | 55, _ => audited55
  | 56, _ => audited56
  | 57, _ => audited57
  | 58, _ => audited58
  | 59, _ => audited59
  | 60, _ => audited60
  | 61, _ => audited61
  | 62, _ => audited62
  | 63, _ => audited63
  | 64, _ => audited64
  | 65, _ => audited65
  | 66, _ => audited66
  | 67, _ => audited67
  | 68, _ => audited68
  | 69, _ => audited69
  | 70, _ => audited70
  | 71, _ => audited71
  | 72, _ => audited72
  | 73, _ => audited73
  | 74, _ => audited74
  | 75, _ => audited75
  | 76, _ => audited76
  | 77, _ => audited77
  | 78, _ => audited78
  | 79, _ => audited79
  | 80, _ => audited80
  | 81, _ => audited81
  | 82, _ => audited82
  | 83, _ => audited83
  | 84, _ => audited84
  | 85, _ => audited85
  | 86, _ => audited86
  | 87, _ => audited87
  | 88, _ => audited88
  | 89, _ => audited89
  | n+90, h => by omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem verified_sample (n : Nat) (hn : n < 715) : sampleOK n = true := by
  have hg := all_groups (n/8) (by omega)
  have hj : n % 8 ∈ List.range (min 8 (715 - 8*(n/8))) := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hg _ hj
  have he : 8*(n/8)+n%8 = n := by omega
  simpa only [he] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem maskColumns_equiv : ∀ m : Fin 512, maskColumns m.val =
    HammingMask.maskColumnsWith allColumns testPlanes m.val := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem present_sound {k m : ℕ} (hm : m < 512) (hk : k < 9597)
    (col : HammingNormalization.Column) (hs : ∀ r b, (testPlanes r b).testBit k = (col r).val.testBit b.val)
    (h : (maskColumns m).testBit k = true) : ∃ a, HammingMask.fiberMask col a = m := by
  apply HammingMask.maskColumnsWith_sound (univ := allColumns) (planes := testPlanes) hm (by simp only [allColumns, Nat.testBit_two_pow_sub_one, decide_eq_true hk]) col hs
  rwa [← maskColumns_equiv ⟨m, hm⟩]

end HammingReflect
namespace HammingReflect
open HammingExtension HammingFinish HammingInterpret HammingPalettes HammingSymmetry

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem decode_eq (code : ℕ) : HammingOrbit.decode code = HammingPalettes.decode code := by
  funext r
  apply Fin.ext
  have pow_eq : (2 : ℕ) ^ (3*r.val) = 8^r.val := by rw [pow_mul]; norm_num
  simp [HammingOrbit.decode, HammingPalettes.decode, HammingOrbit.symbol, HammingOrbit.digit,
    Nat.shiftRight_eq_div_pow, pow_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem sample_census {n k : ℕ} (third : ℕ) (hk : k < 9597) (active : HammingSwap.retainedClass false n = true)
    (ok : sampleOK n = true) (hplanes : ∀ r b, (testPlanes r b).testBit k =
      (HammingOrbit.decode third r).val.testBit b.val) :
    CensusAt (mkRows (HammingOrbit.decode (codeA n)) (HammingOrbit.decode (codeB n))
      (HammingOrbit.decode third)) := by
  let A := codeA n
  let B := codeB n
  let D := HammingOrbit.decode third
  let rows := mkRows (HammingOrbit.decode A) (HammingOrbit.decode B) D
  have localScore (i : Fin 36) : keyAt (palette A) (palette B) i.val =
      columnWeight (fun r => rows r 0) (firstChar i) + columnWeight (fun r => rows r 1) (secondChar i) := by
    change _ = columnWeight (HammingOrbit.decode A) (firstChar i) + columnWeight (HammingOrbit.decode B) (secondChar i)
    rw [decode_eq A, decode_eq B]
    change _ = colorWeight A (firstChar i) + colorWeight B (secondChar i)
    exact congrArg₂ (·+·) (field_get (colorWeight_lt A) (firstChar i))
      (field_get (colorWeight_lt B) (secondChar i))
  intro inj
  apply concrete_census hk rows (HammingMask.fiberMask D) localScore (HammingMask.fiberMask_lt D)
    (HammingMask.testBit_fiberMask D) (fun m hm => present_sound hm hk D hplanes)
    (gap := gapTable) (chunk := chunkTable) (cert := sampleCert n) _ inj
  simpa only [sampleOK, active, if_true, A, B] using ok

end HammingReflect

namespace HammingReflect
open HammingFinish HammingSymmetry

private theorem range_entry (g : Nat → Nat) (l : List Nat) (eqn : l = (List.range 9597).map g)
    (j : Fin l.length) : l[j.val]'j.isLt = g j.val := by
  subst l
  simp

theorem census_retained_of_planes
    (spec : ∀ (j : Fin HammingNormalization.colCodes.length) (r : Fin 9) (b : Fin 3),
      (testPlanes r b).testBit j.val = (HammingMask.decode HammingNormalization.colCodes[j.val] r).val.testBit b.val)
    (accepted : ∀ n : Nat, n < 715 → sampleOK n = true)
    (i : Fin 715) (hi : HammingSwap.retainedClass false i.val = true) (k : Nat) (hk : k < 9597) :
    CensusAt (mkRows (HammingOrbit.decode (HammingOrbit.repA i.val))
      (HammingOrbit.decode (HammingOrbit.repB i.val)) (HammingOrbit.decode (HammingOrbit.source k))) := by
  apply sample_census _ hk hi (accepted i i.isLt)
  intro r b
  have len : HammingNormalization.colCodes.length = 9597 := by rw [HammingOrbit.sourceList]; simp
  let j : Fin HammingNormalization.colCodes.length := ⟨k, len ▸ hk⟩
  have h := spec j r b
  rw [range_entry _ _ HammingOrbit.sourceList j] at h
  rw [decode_eq]
  exact h

theorem census_retained (i : Fin 715) (hi : HammingSwap.retainedClass false i.val = true)
    (k : Nat) (hk : k < 9597) :
    CensusAt (mkRows (HammingOrbit.decode (HammingOrbit.repA i.val))
      (HammingOrbit.decode (HammingOrbit.repB i.val)) (HammingOrbit.decode (HammingOrbit.source k))) :=
  census_retained_of_planes HammingMask.compactPlanes_spec verified_sample i hi k hk

end HammingReflect

theorem OMA.solution : OMA.R_mo_514640_R2.H3 := by
  intro probes h
  exact HammingFinish.no_nine_from_class_certificates false
    HammingOrbit.firstChecked HammingOrbit.secondChecked HammingReflect.census_retained probes
    (by simp [HammingFinish.sameAlphabetSize, h])
