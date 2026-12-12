import OMAReductions.R_oeis_a164735_R1_H2_R1


/-! Recover the multiplicities of positive Kaprekar gaps directly from a sorted
decimal digit histogram. Ranks start at zero at the outermost digit pair. -/
namespace KaprekarGapRanks
open Finset

private def ranks {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :=
  (univ.filter p).card

/-- A downward closed predicate holds exactly below its cardinality. -/
private theorem rank_iff {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (down : ∀ {i j}, i ≤ j → p j → p i) (i : Fin n) : p i ↔ i.val < ranks p := by
  constructor
  · intro hi
    have incl : Iic i ⊆ univ.filter p := fun j hj => mem_filter.mpr
      ⟨mem_univ _,down (mem_Iic.mp hj) hi⟩
    have size := card_le_card incl
    simpa [ranks,Fin.card_Iic] using size
  · intro lt
    by_contra hn
    have incl : univ.filter p ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge (fun hij => hn (down hij (mem_filter.mp hj).2)))
    have size := card_le_card incl
    change i.val < (univ.filter p).card at lt
    rw [Fin.card_Iio] at size
    omega

/-- The histogram of a digit word indexed from the least to the greatest digit. -/
private def histogram {n : ℕ} (x : Fin n → Fin 10) (j : Fin 10) : ℕ := ranks (fun i => x i = j)

/-- Number of outward ranks at which the high digit exceeds the low digit by at least d. -/
private def gapRanks {n : ℕ} (x : Fin n → Fin 10) (d : ℕ) :=
  ranks (fun i => d ≤ (x i.rev).val - (x i).val)

/-- Histogram version of the rank count, using the lower and upper digit tails. -/
private def threshold (h : Fin 10 → ℕ) (d : ℕ) :=
  (univ.filter (fun j : Fin 10 => j.val+d < 10)).sup (fun j =>
    min (∑ k ∈ univ.filter (fun k : Fin 10 => k ≤ j), h k)
        (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d ≤ k.val), h k))

private theorem sum_hist {n : ℕ} (x : Fin n → Fin 10) (t : Finset (Fin 10)) :
    ∑ k ∈ t, histogram x k = ranks (fun i => x i ∈ t) :=
  sum_card_fiberwise_eq_card_filter univ t x

theorem gapRanks_eq_threshold {n d : ℕ} (hd : 0 < d) (x : Fin n → Fin 10) (sx : Monotone x) :
    gapRanks x d = threshold (histogram x) d := by
  let P (i : Fin n) := d ≤ (x i.rev).val - (x i).val
  let A (j : Fin 10) (i : Fin n) := x i ≤ j
  let B (j : Fin 10) (i : Fin n) := j.val+d ≤ (x i.rev).val
  let J := univ.filter (fun j : Fin 10 => j.val+d<10)
  let T (j : Fin 10) := min (ranks (A j)) (ranks (B j))
  have revmono {i k : Fin n} (hik : i ≤ k) : (x k.rev).val ≤ (x i.rev).val :=
    sx (Fin.rev_le_rev.mpr hik)
  have pd {i k : Fin n} (hik : i ≤ k) (hk : P k) : P i := by
    have a : (x i).val ≤ (x k).val := sx hik
    have b := revmono hik
    dsimp [P] at *
    omega
  have ra (j : Fin 10) (i : Fin n) := rank_iff (A j)
    (fun {_ _} hik hk => (sx hik).trans hk) i
  have rb (j : Fin 10) (i : Fin n) := rank_iff (B j)
    (fun {_ _} hik hk => hk.trans (revmono hik)) i
  have rep : threshold (histogram x) d = J.sup T := by
    unfold threshold
    congr 1
    funext j
    simp only [sum_hist]
    change min _ _ = min (ranks (A j)) (ranks (B j))
    congr 1
    · simp [ranks,A]
    · simp only [mem_filter,mem_univ,true_and]
      exact card_equiv Fin.revPerm (by intro i; simp [B])
  rw [rep]
  change ranks P = J.sup T
  have rankN (p : Fin n → Prop) [DecidablePred p] : ranks p ≤ n := by
    simpa [ranks] using (card_le_card (filter_subset p (univ : Finset (Fin n))))
  apply Nat.le_antisymm
  · by_contra! small
    let i : Fin n := ⟨J.sup T,lt_of_lt_of_le small (rankN P)⟩
    have atI : P i := (rank_iff P pd i).2 small
    have hgap : (x i).val+d ≤ (x i.rev).val := by dsimp [P] at atI; omega
    have hj : x i ∈ J := mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hgap (x i.rev).isLt⟩
    have lt : i.val < T (x i) := lt_min ((ra _ _).1 le_rfl) ((rb _ _).1 hgap)
    exact (Nat.not_lt_of_ge (le_sup (f:=T) hj)) lt
  · apply Finset.sup_le
    intro j hj
    by_contra! small
    have tn : T j ≤ n := le_trans (min_le_left _ _) (rankN (A j))
    let i : Fin n := ⟨ranks P,lt_of_lt_of_le small tn⟩
    have lt : i.val < min (ranks (A j)) (ranks (B j)) := small
    have lo : (x i).val ≤ j.val := (ra _ _).2 (lt_of_lt_of_le lt (min_le_left _ _))
    have hi := (rb j i).2 (lt_of_lt_of_le lt (min_le_right _ _))
    have atI : P i := by dsimp [B] at hi; dsimp [P]; omega
    exact Nat.lt_irrefl _ ((rank_iff P pd i).1 atI)

/-- Differencing two consecutive threshold counts gives the exact multiplicity. -/
theorem exact_multiplicity {n d : ℕ} (hd : 0 < d) (x : Fin n → Fin 10) (sx : Monotone x) :
    (univ.filter (fun i => (x (Fin.rev i)).val - (x i).val = d)).card =
      threshold (histogram x) d - threshold (histogram x) (d+1) := by
  rw [← gapRanks_eq_threshold hd x sx, ← gapRanks_eq_threshold (Nat.zero_lt_succ d) x sx]
  let g (i : Fin n) := (x i.rev).val - (x i).val
  let s := univ.filter (fun i => d ≤ g i)
  let t := univ.filter (fun i => d+1 ≤ g i)
  have sub : t ⊆ s := by intro i hi; exact mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hi).2; omega⟩
  have eq : univ.filter (fun i => g i = d) = s \ t := by
    ext i
    simp [s,t]
    omega
  change (univ.filter (fun i => g i = d)).card = s.card - t.card
  rw [eq,card_sdiff_of_subset sub]

private theorem count_ofFn {n : ℕ} (f : Fin n → ℕ) (d : ℕ) :
    (List.ofFn f).count d = ranks (fun i => f i = d) := by
  have u : (List.finRange n).toFinset = univ := by ext i; simp
  have h := (List.nodup_finRange n).card_eq_countP (P:=fun i => f i = d)
  rw [u] at h
  simpa [ranks,List.ofFn_eq_map,List.count_eq_countP,Function.comp_def,Bool.beq_eq_decide_eq] using h.symm

private def gaps (xs : List ℕ) := List.zipWith (fun a b : ℕ => b-a) xs xs.reverse

private theorem gaps_ofFn (xs : List ℕ) :
    gaps xs = List.ofFn (fun i : Fin xs.length => xs.get i.rev - xs.get i) := by
  apply List.ext_getElem
  · simp [gaps]
  · intro i hi hi'
    have e : xs.length-1-i = xs.length-(i+1) := by omega
    simp [gaps,List.getElem_reverse,Fin.rev,List.get_eq_getElem,e]

/-- The exact positive gap count of the literal outside-in pairing of a sorted
list is computed by two evaluations on its ordinary digit counts. -/
theorem list_gap_count (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·))
    (decimal : ∀ a ∈ xs, a < 10) {d : ℕ} (hd : 0 < d) :
    (gaps xs).count d = threshold (fun j => xs.count j.val) d -
      threshold (fun j => xs.count j.val) (d+1) := by
  let x (i : Fin xs.length) : Fin 10 := ⟨xs.get i,decimal _ (List.get_mem xs i)⟩
  have mono : Monotone x := fun _ _ h => sorted.rel_get_of_le h
  have hhist : histogram x = fun j => xs.count j.val := by
    funext j
    have eq := count_ofFn xs.get j.val
    rw [List.ofFn_get] at eq
    simpa [histogram,x,ranks,Fin.ext_iff] using eq.symm
  rw [gaps_ofFn,count_ofFn,← hhist]
  exact exact_multiplicity hd x mono

private abbrev Pair := ℕ × ℕ
private def pairGap (p : Pair) := p.2-p.1
private def pairedInput (ps : List Pair) (z c : ℕ) :=
  ps.map Prod.fst ++ (List.replicate z c ++ ps.reverse.map Prod.snd)

private theorem zip_pairs (ps : List Pair) (f : ℕ → ℕ → ℕ) :
    List.zipWith f (ps.map Prod.fst) (ps.map Prod.snd) =
      ps.map (fun p => f p.1 p.2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

private theorem zip_reversed_pairs (ps : List Pair) (legal : ∀ p ∈ ps, p.1 < p.2) :
    List.zipWith (fun a b : ℕ => b-a) (ps.map Prod.snd) (ps.map Prod.fst) =
      List.replicate ps.length 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := legal p (by simp)
    simp [Nat.sub_eq_zero_of_le hp.le,ih (fun t ht => legal t (by simp [ht])), List.replicate_succ]

private theorem zip_center (z c : ℕ) :
    List.zipWith (fun a b : ℕ => b-a) (List.replicate z c) (List.replicate z c) =
      List.replicate z 0 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ]

/-- All positive pair multiplicities in the registered column subtraction
model follow directly from the input histogram, independently of width. -/
theorem column_multiplicity (ps : List Pair) (z c : ℕ)
    (legal : ∀ p ∈ ps, p.1<p.2 ∧ p.2<10) (hc : c<10)
    (sorted : (pairedInput ps z c).Pairwise (· ≤ ·)) {d : ℕ} (hd : 0<d) :
    (ps.map pairGap).count d =
      threshold (fun j => (pairedInput ps z c).count j.val) d -
      threshold (fun j => (pairedInput ps z c).count j.val) (d+1) := by
  have bounds : ∀ a ∈ pairedInput ps z c, a<10 := by
    intro a ha
    simp only [pairedInput,List.mem_append,List.mem_map,List.mem_replicate,List.mem_reverse] at ha
    rcases ha with ⟨p,hp,rfl⟩ | ⟨_,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (legal p hp).1.trans (legal p hp).2
    · exact hc
    · exact (legal p hp).2
  have rev : (pairedInput ps z c).reverse =
      ps.map Prod.snd ++ (List.replicate z c ++ ps.reverse.map Prod.fst) := by
    simp [pairedInput,List.map_reverse,List.append_assoc]
  have form : gaps (pairedInput ps z c) =
      ps.map pairGap ++ (List.replicate z 0 ++ List.replicate ps.length 0) := by
    unfold gaps
    rw [rev]
    unfold pairedInput
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp), zip_center,zip_pairs,
      zip_reversed_pairs _ (fun p hp => (legal p (by simpa using hp)).1)]
    simp [pairGap]
  have h := list_gap_count _ sorted bounds hd
  rw [form] at h
  simpa [List.count_append,List.count_replicate, Nat.ne_of_gt hd,Ne.symm (Nat.ne_of_gt hd)] using h

/-- The number of strictly positive column gaps equal to d. -/
private def multiplicity (h : Fin 10 → ℕ) (d : ℕ) :=
  if d=0 then 0 else threshold h d - threshold h (d+1)

private theorem reflected_count (ps : List Pair)
    (legal : ∀ p ∈ ps, pairGap p ≤ 9) (i : ℕ) (hi : i ≤ 9) :
    (ps.map (fun p => 9-pairGap p)).count i = (ps.map pairGap).count (9-i) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := legal p (by simp)
    have hh := ih (fun t ht => legal t (by simp [ht]))
    have e : 9-pairGap p = i ↔ pairGap p = 9-i := by omega
    by_cases eq : 9-pairGap p = i
    · have inv : 9-(9-i) = i := by omega
      simp [e.mp eq,inv,hh]
    · simp [eq,mt e.mpr eq,hh]

/-- A full-width step expressed entirely by the width and the two histograms.
L and H must be the least and greatest positive gaps that actually occur. -/
private def arithmeticStep (n : ℕ) (h k : Fin 10 → ℕ) : Prop :=
  let e := multiplicity h
  let z := n - 2 * ∑ j ∈ range 10, e j
  let ind (i j : ℕ) : ℤ := if j=i then 1 else 0
  ∃ L H : ℕ, 0<e L ∧ 0<e H ∧ (∀ d, 0<e d → L≤d ∧ d≤H) ∧
    ∀ i : Fin 10, (k i : ℤ) = (e i.val : ℤ) + (e (9-i.val) : ℤ) +
      (if i.val=9 then (z : ℤ) else 0) + (ind i.val (10-H) - ind i.val (9-H) +
      ind i.val (L-1) - ind i.val L)

open OMA.S_oeis_a164735 in
theorem full_width_step (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length) :
    arithmeticStep (Nat.digits 10 x).length (fun j => (Nat.digits 10 x).count j.val)
      (fun j => (Nat.digits 10 (kaprekar x)).count j.val) := by
  obtain ⟨ps,z,c,legal,hn,hc,hin,hout⟩ := KaprekarHistogram.digit_word_of_width x nz width
  change (Nat.digits 10 x).insertionSort (· ≤ ·) = pairedInput ps z c at hin
  have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hin] at sorted
  let h (j : Fin 10) := (Nat.digits 10 x).count j.val
  let g := ps.map pairGap
  have input : (fun j : Fin 10 => (pairedInput ps z c).count j.val) = h := by
    funext j
    rw [← hin]
    exact (List.perm_insertionSort (· ≤ ·) _).count_eq _
  have gd (p : Pair) (hp : p ∈ ps) : 0<pairGap p ∧ pairGap p≤9 := by
    have he := legal p hp
    dsimp [pairGap]
    omega
  have cm (d : ℕ) : g.count d = multiplicity h d := by
    by_cases hd : d=0
    · subst d
      have no0 : 0 ∉ g := by
        rintro hm
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
        have := (gd p hp).1
        omega
      simpa [multiplicity] using List.count_eq_zero_of_not_mem no0
    · have he := column_multiplicity ps z c legal hc sorted (Nat.pos_of_ne_zero hd)
      rw [input] at he
      simpa [multiplicity, hd,g] using he
  have middle : (Nat.digits 10 x).length - 2*∑ j ∈ range 10, multiplicity h j = z := by
    have cc := Multiset.sum_count_eq_card (s:=range 10) (m:=(g : Multiset ℕ)) (by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show j ∈ g from hj)
      exact mem_range.mpr (by have := (gd p hp).2; omega))
    simp only [Multiset.coe_count,Multiset.coe_card] at cc
    simp_rw [← cm]
    rw [cc]
    have len := congrArg List.length hin
    simp [pairedInput] at len
    simp [g]
    omega
  have order : g.Pairwise (· ≥ ·) := by
    have lo := (List.pairwise_append.mp sorted).1
    have hi := (List.pairwise_append.mp (List.pairwise_append.mp sorted).2.1).2.1
    rw [List.map_reverse,List.pairwise_reverse,List.pairwise_map] at hi
    rw [List.pairwise_map] at lo
    exact List.pairwise_map.mpr (lo.imp₂ (fun a b hl hu => by dsimp [pairGap]; omega) hi)
  have gne : g≠[] := by simpa [g] using hn
  let L := g.getLast gne
  let H := g.head gne
  have last : L=pairGap (ps.getLast hn) := by simp [L,g,List.getLast_map]
  have head : H=pairGap (ps.head hn) := by simp [H,g,List.head_map]
  refine ⟨L,H,?_,?_,?_,?_⟩
  · rw [← cm]; exact List.count_pos_iff.mpr (List.getLast_mem gne)
  · rw [← cm]; exact List.count_pos_iff.mpr (List.head_mem gne)
  · intro d hd
    have hm := List.count_pos_iff.mp ((cm d).symm ▸ hd)
    exact ⟨order.rel_getLast hm,order.rel_head hm⟩
  · intro i
    let ind (a b : ℕ) : ℤ := if b=a then 1 else 0
    have id := KaprekarHistogram.word_histogram ps z i.val hn
    change ((_ : List ℕ).count i.val : ℤ) = (g.count i.val : ℤ) +
      ((ps.map (fun p => 9-pairGap p)).count i.val : ℤ) + (if i.val=9 then (z:ℤ) else 0) +
      (ind i.val (10-pairGap (ps.head hn)) - ind i.val (9-pairGap (ps.head hn)) +
       ind i.val (pairGap (ps.getLast hn)-1) - ind i.val (pairGap (ps.getLast hn))) at id
    rw [← hout,reflected_count ps (fun p hp => (gd p hp).2) _ (by omega : i.val ≤ 9)] at id
    change ((Nat.digits 10 (kaprekar x)).count i.val : ℤ) = (multiplicity h i.val : ℤ) +
      (multiplicity h (9-i.val) : ℤ) +
      (if i.val=9 then (((Nat.digits 10 x).length - 2*∑ j ∈ range 10, multiplicity h j : ℕ) : ℤ) else 0) +
      (ind i.val (10-H) - ind i.val (9-H) + ind i.val (L-1) - ind i.val L)
    rw [middle,head,last,← cm,← cm]
    exact id

end KaprekarGapRanks


/-! A full-width decimal step with two or more output zeroes can only lose
zeroes. Equality forces the outer and inner borrows to cancel exactly. -/
namespace KaprekarZeroBound
open OMA.S_oeis_a164735
private abbrev Pair := ℕ × ℕ
private def gap (p : Pair) := p.2-p.1
private def asc (ps : List Pair) (z c : ℕ) :=
  ps.map Prod.fst ++ (List.replicate z c ++ ps.reverse.map Prod.snd)
private def neg : List Pair → List ℕ
  | [] => []
  | p::ps => (10-gap p)::ps.map (fun t => 9-gap t)
private def pos : List Pair → List ℕ
  | [] => []
  | p::ps => (gap p-1)::ps.map gap
private def word (ps : List Pair) (z : ℕ) := neg ps ++ (List.replicate z 9 ++ pos ps.reverse)

private theorem gapBound {ps : List Pair} {z c : ℕ} (hn : ps≠[])
    (hs : (asc ps z c).Pairwise (· ≤ ·)) (t : Pair) (ht : t∈ps) :
    gap t ≤ gap (ps.head hn) := by
  obtain ⟨p,qs,rfl⟩ := List.exists_cons_of_ne_nil hn
  rcases List.mem_cons.mp ht with rfl | ht
  · rfl
  · have hl := (List.pairwise_append.mp hs).1
    have hh := (List.pairwise_append.mp (List.pairwise_append.mp hs).2.1).2.1
    change (p.1 :: qs.map Prod.fst).Pairwise (· ≤ ·) at hl
    have l := (List.pairwise_cons.mp hl).1 _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil] at hh
    have u := (List.pairwise_append.mp hh).2.2 _ (List.mem_map.mpr ⟨t,by simpa using ht,rfl⟩) p.2 (by simp)
    change t.2-t.1 ≤ p.2-p.1
    omega

private theorem nine_bound (ps : List Pair) (legal : ∀ t ∈ ps, t.1 < t.2 ∧ t.2 < 10) :
    (ps.map gap).count 9 ≤ (ps.map Prod.fst).count 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := legal p (by simp)
    have h := ih (fun t ht => legal t (by simp [ht]))
    by_cases he : gap p = 9
    · have hz : p.1 = 0 := by unfold gap at he; omega
      simp [he,hz,h]
    · simp [List.count_cons,he,beq_iff_eq]
      omega

private theorem edge {ps : List Pair} {z c : ℕ} (hn : ps ≠ [])
    (legal : ∀ t ∈ ps, t.1<t.2 ∧ t.2<10) (hs : (asc ps z c).Pairwise (· ≤ ·))
    (big : 1 < (word ps z).count 0) :
    (word ps z).count 0 ≤ (asc ps z c).count 0 ∧
    ((word ps z).count 0 = (asc ps z c).count 0 → ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      (word ps z).count (9-i) = (word ps z).count i) := by
  let H := gap (ps.head hn)
  let L := gap (ps.getLast hn)
  have hp := legal (ps.head hn) (List.head_mem hn)
  have hq := legal (ps.getLast hn) (List.getLast_mem hn)
  have hH : 1≤H ∧ H≤9 := by dsimp [H,gap]; omega
  have hL : 1≤L ∧ L≤9 := by dsimp [L,gap]; omega
  have no0 : 0 ∉ ps.map gap := by
    intro hm
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hm
    have := legal t ht
    unfold gap at e
    omega
  have reflc : (ps.map (fun t => 9-gap t)).count 0 = (ps.map gap).count 9 := by
    clear * - legal
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := legal p (by simp)
      have ht := ih (fun t hm => legal t (by simp [hm]))
      have h9 : gap p ≤ 9 := by dsimp [gap]; omega
      by_cases e : gap p = 9
      · simp [e,ht]
      · have u : 9-gap p ≠ 0 := by omega
        simp [e,u,ht]
  have hist := KaprekarHistogram.word_histogram ps z 0 hn
  change ((word ps z).count 0 : ℤ) = ((ps.map gap).count 0 : ℤ) +
    ((ps.map (fun t => 9-gap t)).count 0 : ℤ) + (if (0:ℕ)=9 then (z:ℤ) else 0) +
    ((if 10-H=0 then (1:ℤ) else 0) - (if 9-H=0 then 1 else 0) +
     (if L-1=0 then 1 else 0) - (if L=0 then 1 else 0)) at hist
  rw [List.count_eq_zero_of_not_mem no0,reflc] at hist
  have nH : 10-H≠0 := by omega
  have nL : L≠0 := by omega
  simp only [if_neg (by decide : ¬ (0:ℕ)=9),if_neg nH,if_neg nL,Nat.cast_zero,zero_add,add_zero,sub_zero] at hist
  have h9 : 0 < (ps.map gap).count 9 := by split_ifs at hist <;> omega
  obtain ⟨t,ht,et⟩ := List.mem_map.mp (List.count_pos_iff.mp h9)
  have bound := gapBound hn hs t ht
  have hmax : H=9 := by change gap t ≤ H at bound; omega
  have nb := nine_bound ps legal
  have le : (ps.map Prod.fst).count 0 ≤ (asc ps z c).count 0 := by simp [asc]
  rw [hmax] at hist
  norm_num at hist
  refine ⟨by split_ifs at hist <;> omega, ?_⟩
  intro same i hi hi'
  have hmin : L=1 := by split_ifs at hist <;> omega
  have diff := KaprekarHistogram.interior_differences ps z hn legal i hi hi'
  let f (x : ℕ) (j : ℕ) : ℤ := if j=x then 1 else 0
  let corr (x : ℕ) := f x (10-H) - f x (9-H) + f x (L-1) - f x L
  change ((word ps z).count (9-i) : ℤ) - (word ps z).count i = corr (9-i) - corr i at diff
  simp [corr,hmax,hmin] at diff
  omega

private def zeros (x : ℕ) := (Nat.digits 10 x).count 0

theorem zero_edge {x : ℕ} (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (large : 1 < zeros (kaprekar x)) :
    zeros (kaprekar x) ≤ zeros x ∧ (zeros (kaprekar x) = zeros x →
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      (Nat.digits 10 (kaprekar x)).count (9-i)=(Nat.digits 10 (kaprekar x)).count i) := by
  obtain ⟨ps,z,c,legal,hn,_,hin,hout⟩ := KaprekarHistogram.digit_word_of_width x nz width
  change (Nat.digits 10 x).insertionSort (· ≤ ·) = asc ps z c at hin
  change Nat.digits 10 (kaprekar x) = word ps z at hout
  have hs := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hin] at hs
  have cnt : (asc ps z c).count 0 = zeros x := by
    rw [← hin]
    exact (List.perm_insertionSort (· ≤ ·) _).count_eq _
  have result := edge hn legal hs (by simpa [zeros,hout] using large)
  simpa only [← hout,cnt,zeros] using result

private def balanced (x : ℕ) := ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
  (Nat.digits 10 x).count (9-i) = (Nat.digits 10 x).count i

private theorem edge_of_width {x y : ℕ} (h : kaprekar x = y)
    (w : numDigits y = numDigits x) (large : 1 < zeros y) :
    zeros y ≤ zeros x ∧ (zeros y = zeros x → balanced y) := by
  subst y
  have nz : kaprekar x ≠ 0 := by
    intro e
    simp [zeros,e] at large
  have nx : x ≠ 0 := by rintro rfl; exact nz rfl
  exact zero_edge nz (by simpa [numDigits,nz,nx] using w) large

/-- At every vertex of an unbalanced full-width three-cycle, digit 0 occurs
at most once. The unbalanced vertex may be at any location in the orbit. -/
theorem few_zeroes {x y z : ℕ}
    (hxy : kaprekar x=y) (hyz : kaprekar y=z) (hzx : kaprekar z=x)
    (wxy : numDigits y=numDigits x) (wyz : numDigits z=numDigits y)
    (unbalanced : ¬ balanced x) : zeros x ≤ 1 ∧ zeros y ≤ 1 ∧ zeros z ≤ 1 := by
  have wzx := (wyz.trans wxy).symm
  have hx : zeros x ≤ 1 := by
    by_contra! big
    have zx := edge_of_width hzx wzx big
    have yz := edge_of_width hyz wyz (by omega : 1 < zeros z)
    have xy := edge_of_width hxy wxy (by omega : 1 < zeros y)
    exact unbalanced (zx.2 (by omega))
  have hy : zeros y ≤ 1 := by
    by_contra! big
    have := (edge_of_width hxy wxy big).1
    omega
  refine ⟨hx,hy,?_⟩
  by_contra! big
  have := (edge_of_width hyz wyz big).1
  omega

private abbrev Hist := Fin 10 → ℕ
private def raw (h : Hist) :=
  let xs := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
  Nat.ofDigits 10 xs - Nat.ofDigits 10 xs.reverse
private def hist (x : ℕ) (i : Fin 10) := (Nat.digits 10 x).count i.val
private def step (h : Hist) := hist (raw h)

/-- The zero bound in the raw histogram variables of the registered problem. -/
theorem histogram_zero_bound {h : Hist} {n : ℕ}
    (period : step (step (step h)) = h)
    (wx : numDigits (raw (step (step h))) = n) (wy : numDigits (raw h) = n)
    (wz : numDigits (raw (step h)) = n)
    (unequal : ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5)) :
    h 0 ≤ 1 ∧ step h 0 ≤ 1 ∧ step (step h) 0 ≤ 1 := by
  let x := raw (step (step h))
  let y := raw h
  let z := raw (step h)
  have hx : hist x = h := period
  have k (a : ℕ) : raw (hist a) = kaprekar a := KaprekarHistogram.out_hist a
  have xy : kaprekar x=y := by rw [← k,hx]
  have yz : kaprekar y=z := (k _).symm
  have zx : kaprekar z=x := (k _).symm
  have b : ¬ balanced x := by
    intro bal
    apply unequal
    rw [← hx]
    exact ⟨(bal 1 (by decide) (by decide)).symm, (bal 2 (by decide) (by decide)).symm,
      (bal 3 (by decide) (by decide)).symm,(bal 4 (by decide) (by decide)).symm⟩
  have three := few_zeroes xy yz zx (wy.trans wx.symm) (wz.trans wy.symm) b
  exact ⟨(congrFun hx 0) ▸ three.1, three.2⟩

end KaprekarZeroBound

namespace OMA.R_oeis_a164735_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a164735

private abbrev Hist := Fin 10 → ℕ
private def raw (h : Hist) :=
  let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
  Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
private def hist (x : ℕ) (i : Fin 10) := (Nat.digits 10 x).count i.val
private def step (h : Hist) := hist (raw h)

private theorem digit_sum (x : ℕ) : ∑ i, hist x i = (Nat.digits 10 x).length := by
  unfold hist
  rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.digits 10 x).count i) 10]
  simpa only [Multiset.coe_count,Multiset.coe_card] using Multiset.sum_count_eq_card (s:=range 10) (m:=(Nat.digits 10 x : Multiset ℕ))
    (fun a ha => mem_range.mpr (Nat.digits_lt_base (by decide) (show a ∈ Nat.digits 10 x from ha)))

/-- None of the three states of an unbalanced arithmetic cycle contains a nine. -/
def H1 : Prop := ∀ n : ℕ,
  let K (h : Fin 10 → ℕ) (d : ℕ) := (univ.filter (fun j : Fin 10 => j.val+d<10)).sup
    (fun j => min (∑ k ∈ univ.filter (fun k : Fin 10 => k≤j), h k)
      (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d≤k.val), h k))
  let E (h : Fin 10 → ℕ) (d : ℕ) := if d=0 then 0 else K h d - K h (d+1)
  let I (i j : ℕ) : ℤ := if j=i then 1 else 0
  let edge (h k : Fin 10 → ℕ) :=
    ∃ L H : ℕ, 0<E h L ∧ 0<E h H ∧ (∀ d, 0<E h d → L≤d ∧ d≤H) ∧
      ∀ i : Fin 10, (k i : ℤ) = (E h i.val : ℤ) + (E h (9-i.val) : ℤ) +
        (if i.val=9 then ((n-2*∑ j ∈ range 10, E h j : ℕ) : ℤ) else 0) +
        (I i.val (10-H) - I i.val (9-H) + I i.val (L-1) - I i.val L)
  ∀ h k l : Fin 10 → ℕ,
    (∑ j, h j)=n → (∑ j, k j)=n → (∑ j, l j)=n →
    h 0≤1 → k 0≤1 → l 0≤1 → edge h k → edge k l → edge l h → k≠h →
    ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5) →
    h 9=0 ∧ k 9=0 ∧ l 9=0

/-- Classify the arithmetic cycles supported on digits zero through eight. -/
def H2 : Prop := ∀ n : ℕ,
  let K (h : Fin 10 → ℕ) (d : ℕ) := (univ.filter (fun j : Fin 10 => j.val+d<10)).sup
    (fun j => min (∑ k ∈ univ.filter (fun k : Fin 10 => k≤j), h k)
      (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d≤k.val), h k))
  let E (h : Fin 10 → ℕ) (d : ℕ) := if d=0 then 0 else K h d - K h (d+1)
  let I (i j : ℕ) : ℤ := if j=i then 1 else 0
  let edge (h k : Fin 10 → ℕ) :=
    ∃ L H : ℕ, 0<E h L ∧ 0<E h H ∧ (∀ d, 0<E h d → L≤d ∧ d≤H) ∧
      ∀ i : Fin 10, (k i : ℤ) = (E h i.val : ℤ) + (E h (9-i.val) : ℤ) +
        (if i.val=9 then ((n-2*∑ j ∈ range 10, E h j : ℕ) : ℤ) else 0) +
        (I i.val (10-H) - I i.val (9-H) + I i.val (L-1) - I i.val L)
  ∀ h k l : Fin 10 → ℕ,
    (∑ j, h j)=n → (∑ j, k j)=n → (∑ j, l j)=n →
    h 0≤1 → k 0≤1 → l 0≤1 → edge h k → edge k l → edge l h → k≠h →
    ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5) →
    h 9=0 → k 9=0 → l 9=0 → ∃ a b c : ℕ,
      h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
      h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
      h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]

theorem main : H1 → H2 → OMA.R_oeis_a164735_R1_H2_R1.H1 := by
  intro noNine classify n
  dsimp only
  intro h live ub
  change step (step (step h))=h ∧ step h≠h ∧ numDigits (raw (step (step h)))=n ∧
    numDigits (raw h)=n ∧ numDigits (raw (step h))=n at live
  obtain ⟨per,ne,w0,w1,w2⟩ := live
  let x := raw (step (step h))
  let y := raw h
  let z := raw (step h)
  have hx : hist x=h := per
  have k (a : ℕ) : raw (hist a) = kaprekar a := KaprekarHistogram.out_hist a
  have xy : kaprekar x=y := by rw [← k,hx]
  have yz : kaprekar y=z := (k _).symm
  have zx : kaprekar z=x := (k _).symm
  have nx : x≠0 := by
    intro ex
    have ey : y=0 := by rw [← xy,ex]; rfl
    apply ne
    change hist y = h
    rw [ey,← hx,ex]
  have nz : z≠0 := by intro ez; apply nx; rw [← zx,ez]; rfl
  have ny : y≠0 := by intro ey; apply nz; rw [← yz,ey]; rfl
  change numDigits x=n at w0
  change numDigits y=n at w1
  change numDigits z=n at w2
  simp only [numDigits,if_neg nx,if_neg ny,if_neg nz] at w0 w1 w2
  have edge {a b : ℕ} (kab : kaprekar a=b) (nb : b≠0)
      (wa : (Nat.digits 10 a).length=n) (wb : (Nat.digits 10 b).length=n) :
      KaprekarGapRanks.arithmeticStep n (hist a) (hist b) := by
    subst b
    rw [← wa]
    exact KaprekarGapRanks.full_width_step a nb (wb.trans wa.symm)
  have ab := edge xy ny w0 w1
  have bc := edge yz nz w1 w2
  have ca := edge zx nx w2 w0
  have sh : (∑ j, hist x j)=n := (digit_sum x).trans w0
  have sk := (digit_sum y).trans w1
  have sl := (digit_sum z).trans w2
  have zeros := KaprekarZeroBound.histogram_zero_bound per
    (by simpa [numDigits,nx] using w0 : numDigits x=n)
    (by simpa [numDigits,ny] using w1 : numDigits y=n)
    (by simpa [numDigits,nz] using w2 : numDigits z=n) ub
  rw [hx] at ab ca sh
  have hn := noNine n h (hist y) (hist z) sh sk sl zeros.1 zeros.2.1 zeros.2.2 ab bc ca ne ub
  obtain ⟨a,b,c,hp⟩ := classify n h (hist y) (hist z) sh sk sl zeros.1 zeros.2.1 zeros.2.2
    ab bc ca ne ub hn.1 hn.2.1 hn.2.2
  refine ⟨a,b,c,?_,hp⟩
  rcases hp with hp | hp | hp <;> rw [hp] at sh <;>
    simp [Fin.sum_univ_succ,Fin.isValue] at sh <;> omega
end OMA.R_oeis_a164735_R1_H2_R1_H1_R1
