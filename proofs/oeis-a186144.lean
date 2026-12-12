import OMAStatements.S_oeis_a186144

/-!
# The farthest permutations for directed rotation and exchange

This proves Ben Whitmore's conjecture in OEIS A186144. Positions and
labels start at zero. The row p is sorted by a positive word whose product
is p⁻¹. All estimates use this directed distance.

The method builds on S. Uskov, A. Chervov, F. Levkovich-Maslyuk, I. Litvak,
A. Smolensky and A. Soibelman, Exact diameter of the symmetric group
with LX generators, v1, https://hexagonmath.org/pdf/2611.00039v1 .
We use their witnesses, shift heights and scan method. Deldor14 also
pointed out the reflected inverse symmetry in the project discussion.

Guide to the proof in dependency order

* Symmetry through Principles classify equality under three bounds.
  The reserve is a sum of crossings. In odd degree overlapping windows
  force a critical table and two possible endpoints, exchanged by word
  reversal. In even degree a shifted crossing count forces a rigid prefix.
* Bellman through Five certify the complete five-card distance table.
* Code through ScanBounds prove both upper estimates. A cyclic inversion
  code describes one pass of successive comparisons. Its deficit locates
  a shorter pass unless every early forward arrow skips only fixed points.
* Cap through DiameterBound prove the lower bound. The position of each
  token limits its wrap count. The parities of those counts bound the
  number of exchanges, including the exceptional pairs in each witness.
* Complete discharges all three bounds and joins the two size ranges.
-/

-- Symmetry
namespace LX

open Equiv OMA.S_oeis_a186144

/-- Reflection interchanging positions zero and one. -/
def J (n : ℕ) : Perm (Fin n) where
  toFun i := haveI := i.neZero; 1 - i
  invFun i := haveI := i.neZero; 1 - i
  left_inv i := by
    letI := i.neZero
    exact sub_sub_self 1 i
  right_inv i := by
    letI := i.neZero
    exact sub_sub_self 1 i

variable {n : ℕ}

theorem J_apply [NeZero n] (i : Fin n) : J n i = 1 - i := rfl

theorem J_inv (n : ℕ) : (J n)⁻¹ = J n := rfl

theorem J_mul_J (n : ℕ) : J n * J n = 1 := by
  simpa only [J_inv] using mul_inv_cancel (J n)

theorem J_mul_J_mul (σ : Perm (Fin n)) : J n * (J n * σ) = σ := by
  rw [← mul_assoc, J_mul_J, one_mul]

theorem J_conj_rotate_inv (n : ℕ) : J n * (finRotate n)⁻¹ * J n = finRotate n := by
  apply Equiv.ext
  intro i
  letI := i.neZero
  change 1 - (finRotate n).symm (1 - i) = finRotate n i
  rw [finRotate_symm_apply, finRotate_apply, sub_sub, sub_sub_self]

theorem J_conj_t_inv (hn : 4 < n) : J n * (t n)⁻¹ * J n = t n := by
  letI : NeZero n := ⟨by omega⟩
  have ht : t n = swap (0 : Fin n) 1 := by
    unfold t
    rw [dif_pos (show 2 ≤ n by omega)]
    exact congrArg (swap (0 : Fin n)) (Fin.one_eq_mk_of_lt (show 1 < n by omega)).symm
  rw [ht, swap_inv, mul_swap_eq_swap_mul, mul_assoc, J_mul_J, mul_one,
    J_apply, J_apply, sub_zero, sub_self, swap_comm]

theorem reflected_inv_mul (σ τ : Perm (Fin n)) :
    J n * (σ * τ)⁻¹ * J n = (J n * τ⁻¹ * J n) * (J n * σ⁻¹ * J n) := by
  simp only [mul_inv_rev, mul_assoc, J_mul_J_mul]

theorem reflected_inv_involutive (σ : Perm (Fin n)) :
    J n * (J n * σ⁻¹ * J n)⁻¹ * J n = σ := by
  simp only [mul_inv_rev, J_inv, inv_inv, mul_assoc, J_mul_J_mul, J_mul_J, mul_one]

/-- Reversing a word in the two directed generators gives the reflected inverse. -/
theorem prod_reverse_generators (hn : 4 < n) (l : List (Perm (Fin n)))
    (hl : ∀ g ∈ l, g = t n ∨ g = finRotate n) :
    l.reverse.prod = J n * l.prod⁻¹ * J n := by
  induction l with
  | nil => simp only [List.reverse_nil, List.prod_nil, inv_one, mul_one, J_mul_J]
  | cons g l ih =>
    have hg : J n * g⁻¹ * J n = g := by
      rcases hl g List.mem_cons_self with rfl | rfl
      · exact J_conj_t_inv hn
      · exact J_conj_rotate_inv n
    have ht := ih (fun x hx => hl x (List.mem_cons_of_mem g hx))
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, reflected_inv_mul, ht, hg]

/-- All lengths occurring in the infimum defining the directed distance. -/
def wordLengths (n : ℕ) (σ : Perm (Fin n)) : Set ℕ :=
  {k : ℕ | ∃ l : List (Perm (Fin n)), l.length = k ∧
    (∀ g ∈ l, g = t n ∨ g = finRotate n) ∧ l.prod = σ}

theorem wordLengths_reflected_inv (hn : 4 < n) (σ : Perm (Fin n)) :
    wordLengths n (J n * σ⁻¹ * J n) = wordLengths n σ := by
  have rev (τ : Perm (Fin n)) : wordLengths n τ ⊆ wordLengths n (J n * τ⁻¹ * J n) := by
    rintro k ⟨l, hk, hl, rfl⟩
    exact ⟨l.reverse, (List.length_reverse.trans hk),
      fun g hg => hl g (List.mem_reverse.mp hg), prod_reverse_generators hn l hl⟩
  refine Set.Subset.antisymm ?_ (rev σ)
  simpa only [reflected_inv_involutive] using rev (J n * σ⁻¹ * J n)

theorem dist_reflected_inv (hn : 4 < n) (σ : Perm (Fin n)) :
    OMA.S_oeis_a186144.dist n (J n * σ⁻¹ * J n) = OMA.S_oeis_a186144.dist n σ :=
  congrArg (fun s : Set ℕ => sInf s) (wordLengths_reflected_inv hn σ)

end LX

-- Height
namespace LX

open Finset

variable {n : ℕ}

/-- Label at position i after shifting all labels by g. -/
def q (p : Equiv.Perm (Fin n)) (g : ℕ) (i : Fin n) : ℕ :=
  ((p i).val + g) % n

/-- Number of backward arrows in the shifted table. -/
def H (p : Equiv.Perm (Fin n)) (g : ℕ) : ℕ :=
  (univ.filter (fun i : Fin n => q p g i < i.val)).card

/-- Number of fixed positions in the shifted table. -/
def f (p : Equiv.Perm (Fin n)) (g : ℕ) : ℕ :=
  (univ.filter (fun i : Fin n => q p g i = i.val)).card

/-- Summing over a full period is independent of the starting point. -/
theorem sum_cyclic_range (n a : ℕ) (w : ℕ → ℕ) :
    (∑ g ∈ range n, w ((a + g) % n)) = ∑ g ∈ range n, w g := by
  induction a with
  | zero =>
    refine sum_congr rfl ?_
    intro g hg
    rw [Nat.zero_add, Nat.mod_eq_of_lt (mem_range.mp hg)]
  | succ a ih =>
    have h := sum_range_succ' (fun g => w ((a + g) % n)) n
    rw [sum_range_succ, Nat.add_mod_right, Nat.add_zero] at h
    rw [← ih, Nat.add_right_cancel h]
    refine sum_congr rfl ?_
    intro g _
    rw [Nat.succ_add, Nat.add_succ]

/-- At a fixed shift each label is used once. -/
theorem q_sum (p : Equiv.Perm (Fin n)) (g : ℕ) (w : ℕ → ℕ) :
    (∑ i : Fin n, w (q p g i)) = ∑ x ∈ range n, w x := by
  calc
    _ = ∑ i : Fin n, w ((i.val + g) % n) :=
      Equiv.sum_comp p (fun i : Fin n => w ((i.val + g) % n))
    _ = ∑ i ∈ range n, w ((i + g) % n) :=
      Fin.sum_univ_eq_sum_range (fun i => w ((i + g) % n)) n
    _ = ∑ i ∈ range n, w ((g + i) % n) := by
      refine sum_congr rfl ?_
      intro i _
      rw [Nat.add_comm i g]
    _ = _ := sum_cyclic_range n g w

theorem sum_below {k : ℕ} (hk : k ≤ n) :
    (∑ x ∈ range n, if x < k then 1 else 0) = k := by
  have h : (range n).filter (fun x => x < k) = range k := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter (s := range n) (fun x => x < k) (fun _ => (1 : ℕ)),
    ← card_eq_sum_ones, h, card_range]

/-- Over all gaps position i contributes exactly i to the total height. -/
theorem height_mean (p : Equiv.Perm (Fin n)) :
    2 * (∑ g ∈ range n, H p g) = n * (n - 1) := by
  have total : (∑ g ∈ range n, H p g) = ∑ i : Fin n, i.val := by
    simp only [H, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    exact (sum_cyclic_range n (p i).val (fun x => if x < i.val then 1 else 0)).trans
      (sum_below i.isLt.le)
  rw [total, Fin.sum_univ_eq_sum_range (fun i => i) n, Nat.mul_comm,
    sum_range_id_mul_two]

/-- The new label is either the successor or zero after wrapping. -/
theorem q_step (p : Equiv.Perm (Fin n)) (hn : 0 < n) (g : ℕ) (i : Fin n) :
    q p (g + 1) i = q p g i + 1 ∨ (q p g i + 1 = n ∧ q p (g + 1) i = 0) := by
  have step : q p (g + 1) i = (q p g i + 1) % n := by
    unfold q
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have lt : q p g i < n := Nat.mod_lt _ hn
  by_cases h : q p g i + 1 < n
  · exact Or.inl (step.trans (Nat.mod_eq_of_lt h))
  · have e : q p g i + 1 = n := by omega
    exact Or.inr ⟨e, by rw [step, e, Nat.mod_self]⟩

/-- Advancing one gap moves one label to zero. Each new fixed position
accounts for one lost backward arrow, with cancellation at position zero. -/
theorem height_step (p : Equiv.Perm (Fin n)) (hn : 0 < n) (g : ℕ) :
    H p (g + 1) + f p (g + 1) = H p g + 1 := by
  have wrap : (∑ i : Fin n, if q p (g + 1) i < 1 then 1 else 0) = 1 :=
    (q_sum p (g + 1) (fun x => if x < 1 then 1 else 0)).trans (sum_below hn)
  refine Eq.trans ?_ (congrArg (fun t : ℕ => H p g + t) wrap)
  simp only [H, f, card_eq_sum_ones, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  have hi := i.isLt
  rcases q_step p hn g i with h | ⟨h, hz⟩ <;> split_ifs <;> omega

end LX

-- Rep
namespace LX

open Finset

variable {n : ℕ}

/-- Number of positive-endpoint backward arrows of gap g. -/
def b (p : Equiv.Perm (Fin n)) (g : ℕ) : ℕ :=
  (univ.filter (fun i : Fin n =>
    0 < (p i).val ∧ (p i).val < i.val ∧ i.val - (p i).val = g)).card

theorem b_zero (p : Equiv.Perm (Fin n)) : b p 0 = 0 := by
  suffices ¬ 0 < b p 0 by omega
  intro h
  unfold b at h
  obtain ⟨i, hi⟩ := card_pos.mp h
  obtain ⟨_, _, lt, eq⟩ := mem_filter.mp hi
  omega

/-- A fixed point beyond a positive gap cannot come from a wrapped label. -/
theorem b_pos_iff (p : Equiv.Perm (Fin n)) {g : ℕ} (hg : 0 < g) (hgn : g < n) :
    0 < b p g ↔ ∃ i : Fin n, g < i.val ∧ q p g i = i.val := by
  unfold b
  rw [card_pos]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨_, pos, lt, eq⟩ := mem_filter.mp hi
    refine ⟨i, by omega, ?_⟩
    unfold q
    rw [show (p i).val + g = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  · rintro ⟨i, gt, hfix⟩
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    unfold q at hfix
    by_cases small : (p i).val + g < n
    · rw [Nat.mod_eq_of_lt small] at hfix
      omega
    · have pi := (p i).isLt
      have wrap : n ≤ (p i).val + g := by omega
      have lt : (p i).val + g - n < n := by omega
      rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt lt] at hfix
      omega

/-- Every backward arrow is counted once except the one ending at zero,
which is backward precisely when the initial gap is nonzero. -/
theorem b_budget (p : Equiv.Perm (Fin n)) (hn : 0 < n) {d : ℕ}
    (hd : d < n) (hinit : q p d ⟨0, hn⟩ = 0) :
    (∑ g ∈ range n, b p g) + (if d = 0 then 0 else 1) = H p 0 := by
  have total : (∑ g ∈ range n, b p g) =
      ∑ i : Fin n, if 0 < (p i).val ∧ (p i).val < i.val then 1 else 0 := by
    simp only [b, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    have mem : i.val - (p i).val ∈ range n :=
      mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
    rw [sum_eq_single_of_mem (i.val - (p i).val) mem]
    · simp
    · intro g _ ne
      exact if_neg (fun h => ne h.2.2.symm)
  let z : Fin n := ⟨0, hn⟩
  let e := p.symm z
  have pe : p e = z := p.apply_symm_apply z
  have init : (p z).val = 0 ↔ d = 0 := by
    change ((p z).val + d) % n = 0 at hinit
    constructor
    · intro h
      rwa [h, Nat.zero_add, Nat.mod_eq_of_lt hd] at hinit
    · intro h
      rwa [h, Nat.add_zero, Nat.mod_eq_of_lt (p z).isLt] at hinit
  have ez : e.val = 0 ↔ d = 0 := by
    rw [← init]
    constructor
    · intro h
      have he : e = z := Fin.ext h
      have hp : p z = z := (congrArg p he.symm).trans pe
      exact congrArg Fin.val hp
    · intro h
      have hp : p z = z := Fin.ext h
      exact congrArg Fin.val (p.injective (pe.trans hp.symm))
  have missing : (∑ i : Fin n, if (p i).val = 0 ∧ 0 < i.val then 1 else 0) =
      (if d = 0 then 0 else 1) := by
    rw [sum_eq_single_of_mem e (mem_univ _)]
    · rw [pe]
      have hz : z.val = 0 := rfl
      split_ifs <;> omega
    · intro i _ ne
      apply if_neg
      intro h
      have hp : p i = z := Fin.ext h.1
      exact ne (p.injective (hp.trans pe.symm))
  rw [total, ← missing, ← sum_add_distrib]
  simp only [H, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl ?_
  intro i _
  rw [q, Nat.add_zero, Nat.mod_eq_of_lt (p i).isLt]
  split_ifs <;> omega

end LX

-- Table
namespace LX

open Finset

variable {n : ℕ}

/-- Extend the shifted permutation by zero beyond its index range. -/
def tab (p : Equiv.Perm (Fin n)) (g i : ℕ) : ℕ :=
  if h : i < n then q p g ⟨i, h⟩ else 0

theorem tab_eq (p : Equiv.Perm (Fin n)) (g : ℕ) {i : ℕ} (hi : i < n) :
    tab p g i = q p g ⟨i, hi⟩ := by
  rw [tab, dif_pos hi]

theorem tab_bounded (p : Equiv.Perm (Fin n)) (g i : ℕ) (hi : i < n) :
    tab p g i < n := by
  rw [tab_eq p g hi]
  exact Nat.mod_lt _ (by omega)

theorem tab_inj (p : Equiv.Perm (Fin n)) (g i j : ℕ) (hi : i < n) (hj : j < n)
    (he : tab p g i = tab p g j) : i = j := by
  rw [tab_eq p g hi, tab_eq p g hj] at he
  let x : Fin n := ⟨i, hi⟩
  let y : Fin n := ⟨j, hj⟩
  have h : (p x).val + g ≡ (p y).val + g [MOD n] := he
  have hp : p x = p y := Fin.ext
    ((Nat.ModEq.add_right_cancel' g h).eq_of_lt_of_lt (p x).isLt (p y).isLt)
  exact congrArg Fin.val (p.injective hp)

theorem tab_shift (p : Equiv.Perm (Fin n)) (g t i : ℕ) (_hgt : g + t < n)
    (hi : i < n) : tab p (g + t) i = (tab p g i + t) % n := by
  rw [tab_eq p (g + t) hi, tab_eq p g hi]
  unfold q
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem tab_count (p : Equiv.Perm (Fin n)) (g : ℕ) :
    f p g = ((range n).filter (fun i => tab p g i = i)).card := by
  simp only [f, card_eq_sum_ones, sum_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if tab p g i = i then (1 : ℕ) else 0) n]
  refine sum_congr rfl ?_
  intro i _
  rw [tab_eq p g i.isLt]

theorem tab_height (p : Equiv.Perm (Fin n)) (g : ℕ) :
    H p g = ((range n).filter (fun i => tab p g i < i)).card := by
  simp only [H, card_eq_sum_ones, sum_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if tab p g i < i then (1 : ℕ) else 0) n]
  refine sum_congr rfl ?_
  intro i _
  rw [tab_eq p g i.isLt]

theorem tab_mean (p : Equiv.Perm (Fin n)) {m : ℕ} (size : n = 2 * m + 1) :
    ∑ g ∈ range n, H p g = n * m := by
  have h := height_mean p
  rw [show n - 1 = 2 * m by omega, Nat.mul_left_comm n 2 m] at h
  omega

theorem tab_rep (p : Equiv.Perm (Fin n)) (g : ℕ) (hg : 0 < g) (hgn : g < n) :
    0 < b p g ↔ ∃ i, g < i ∧ i < n ∧ tab p g i = i := by
  rw [b_pos_iff p hg hgn]
  constructor
  · rintro ⟨i, hgi, he⟩
    exact ⟨i.val, hgi, i.isLt, (tab_eq p g i.isLt).trans he⟩
  · rintro ⟨i, hgi, hi, he⟩
    exact ⟨⟨i, hi⟩, hgi, (tab_eq p g hi).symm.trans he⟩

theorem tab_first (p : Equiv.Perm (Fin n)) {d : ℕ} (hd : d < n)
    (initial : tab p d 0 = 0) (g : ℕ) (hg : g < n) (he : tab p g 0 = 0) : g = d := by
  have hn : 0 < n := by omega
  rw [tab_eq p d hn] at initial
  rw [tab_eq p g hn] at he
  let a := (p ⟨0, hn⟩).val
  have h : a + g ≡ a + d [MOD n] := he.trans initial.symm
  exact (Nat.ModEq.add_left_cancel' a h).eq_of_lt_of_lt hg hd

/-- The unique gap in one period that fixes position zero. -/
theorem tab_initial (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ∃ d, d < n ∧ tab p d 0 = 0 ∧ ∀ g, g < n → tab p g 0 = 0 → g = d := by
  let d := (n - (p ⟨0, hn⟩).val) % n
  have hd : d < n := Nat.mod_lt _ hn
  have initial : tab p d 0 = 0 := by
    rw [tab_eq p d hn]
    unfold q d
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (p ⟨0, hn⟩).isLt.le, Nat.mod_self]
  exact ⟨d, hd, initial, tab_first p hd initial⟩

theorem tab_budget (p : Equiv.Perm (Fin n)) {d : ℕ} (hd : d < n)
    (initial : tab p d 0 = 0) :
    (∑ g ∈ range n, b p g) + (if d = 0 then 0 else 1) = H p 0 := by
  have hn : 0 < n := by omega
  exact b_budget p hn hd ((tab_eq p d hn).symm.trans initial)

/-- Away from the initial gap, position zero is neither fixed nor backward. -/
theorem tab_few (p : Equiv.Perm (Fin n)) {d : ℕ} (hd : d < n)
    (initial : tab p d 0 = 0) (g : ℕ) (hg : g < n) (ne : g ≠ d) :
    f p g + H p g < n := by
  have nz : tab p g 0 ≠ 0 := fun he => ne (tab_first p hd initial g hg he)
  simp only [tab_count, tab_height, card_eq_sum_ones, sum_filter]
  rw [← sum_add_distrib]
  calc
    _ < ∑ _i ∈ range n, (1 : ℕ) := by
      refine sum_lt_sum ?_ ⟨0, mem_range.mpr (by omega), ?_⟩
      · intro i _
        split_ifs <;> omega
      · simp [nz]
    _ = n := by simp

end LX

-- ReflectGap
namespace LX

variable {n m : ℕ}

/-- Reflection of the inverse exchanges fixed positions complementary to
`g + 1` in the table shifted by `g`. -/
theorem tab_reflect_fixed (p : Equiv.Perm (Fin n)) {g i j : ℕ}
    (hg : g < n) (hi : i < n) (hj : j < n) (hij : i + j = g + 1)
    (h : tab p g i = i) : tab (J n * p⁻¹ * J n) g j = j := by
  have hn : 1 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  let x : Fin n := ⟨i, hi⟩
  let y : Fin n := ⟨j, hj⟩
  let c : Fin n := ⟨g, hg⟩
  have sum : x + y = 1 + c := by
    apply Fin.ext
    rw [Fin.one_eq_mk_of_lt hn]
    change (i + j) % n = (1 + g) % n
    rw [hij, Nat.add_comm g 1]
  have pair (a b : Fin n) (hab : a + b = 1 + c) : J n b + c = a := by
    exact add_right_cancel (show J n b + c + b = a + b by
      rw [J_apply, add_right_comm, sub_add_cancel, hab])
  rw [tab_eq p g hi] at h
  have hx : p x + c = x := Fin.ext h
  have hp : J n y = p x := add_right_cancel ((pair x y sum).trans hx.symm)
  rw [tab_eq _ g hj]
  change (J n (p.symm (J n y)) + c).val = y.val
  rw [hp, p.symm_apply_apply]
  exact congrArg Fin.val (pair y x ((add_comm y x).trans sum))

theorem tab_reflect_two (p : Equiv.Perm (Fin n)) (hm : 3 ≤ m) (size : n = 2 * m + 1)
    (h : tab p (m + 2) 2 = 2) :
    tab (J n * p⁻¹ * J n) (m + 2) (m + 1) = m + 1 :=
  tab_reflect_fixed p (by omega) (by omega) (by omega) (by omega) h

theorem tab_reflect_mid (p : Equiv.Perm (Fin n)) (hm : 3 ≤ m) (size : n = 2 * m + 1)
    (h : tab p (m + 2) (m + 1) = m + 1) :
    tab (J n * p⁻¹ * J n) (m + 2) 2 = 2 :=
  tab_reflect_fixed p (by omega) (by omega) (by omega) (by omega) h

end LX

-- Row
namespace LX

variable {m n : ℕ}

/-- A single shifted row determines the permutation. -/
theorem tab_ext (g : ℕ) {p r : Equiv.Perm (Fin n)}
    (h : ∀ i, i < n → tab p g i = tab r g i) : p = r := by
  apply Equiv.ext
  intro i
  have eq := h i.val i.isLt
  rw [tab_eq p g i.isLt, tab_eq r g i.isLt] at eq
  have he : (p i).val + g ≡ (r i).val + g [MOD n] := eq
  exact Fin.ext ((Nat.ModEq.add_right_cancel' g he).eq_of_lt_of_lt (p i).isLt (r i).isLt)

/-- At shift `m + 2`, the middle interval has a fixed endpoint and a
reflection on its remaining vertices. -/
def oddRow (m : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  tab p (m + 2) 0 = m + 3 ∧
  tab p (m + 2) 1 = m + 2 ∧
  tab p (m + 2) (m + 2) = 1 ∧
  tab p (m + 2) (m + 3) = 0 ∧
  (∀ i, m + 4 ≤ i → i < n → tab p (m + 2) i + i = (m + 4) + (n - 1)) ∧
  ((tab p (m + 2) 2 = 2 ∧ ∀ i, 3 ≤ i → i ≤ m + 1 → tab p (m + 2) i + i = m + 4) ∨
   (tab p (m + 2) (m + 1) = m + 1 ∧ ∀ i, 2 ≤ i → i ≤ m → tab p (m + 2) i + i = m + 2))

theorem oddRow_ends (hm : 3 ≤ m) (size : n = 2 * m + 1) {p : Equiv.Perm (Fin n)}
    (hp : oddRow m p) :
    tab p (m + 2) 2 = 2 ↔ tab p (m + 2) (m + 1) ≠ m + 1 := by
  subst n
  rcases hp.2.2.2.2.2 with ⟨fixed, reflected⟩ | ⟨fixed, reflected⟩
  · have last := reflected (m + 1) (by omega) le_rfl
    exact ⟨fun _ => by omega, fun _ => fixed⟩
  · have first := reflected 2 le_rfl (by omega)
    exact ⟨fun h => by omega, fun h => (h fixed).elim⟩

theorem oddRow_unique (hm : 3 ≤ m) (size : n = 2 * m + 1) {p r : Equiv.Perm (Fin n)}
    (hp : oddRow m p) (hr : oddRow m r)
    (same : tab p (m + 2) 2 = 2 ↔ tab r (m + 2) 2 = 2) : p = r := by
  have ep := oddRow_ends hm size hp
  have er := oddRow_ends hm size hr
  obtain ⟨p0, p1, p2, p3, pt, pc⟩ := hp
  obtain ⟨r0, r1, r2, r3, rt, rc⟩ := hr
  apply tab_ext (m + 2)
  intro i hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = m + 2 ∨ i = m + 3 ∨ m + 4 ≤ i ∨
      (2 ≤ i ∧ i ≤ m + 1) := by omega
  rcases cases_i with rfl | rfl | rfl | rfl | tail | ⟨lo, up⟩
  · exact p0.trans r0.symm
  · exact p1.trans r1.symm
  · exact p2.trans r2.symm
  · exact p3.trans r3.symm
  · exact Nat.add_right_cancel ((pt i tail hi).trans (rt i tail hi).symm)
  rcases pc with ⟨pf, pr⟩ | ⟨pf, pr⟩ <;> rcases rc with ⟨rf, rr⟩ | ⟨rf, rr⟩
  · by_cases e : i = 2
    · subst i
      exact pf.trans rf.symm
    have l : 3 ≤ i := by omega
    exact Nat.add_right_cancel ((pr i l up).trans (rr i l up).symm)
  · exact (er.mp (same.mp pf) rf).elim
  · exact (ep.mp (same.mpr rf) pf).elim
  · by_cases e : i = m + 1
    · subst i
      exact pf.trans rf.symm
    have u : i ≤ m := by omega
    exact Nat.add_right_cancel ((pr i lo u).trans (rr i lo u).symm)

end LX

-- FinalCount
namespace LX

open Equiv OMA.S_oeis_a186144

/-- Some permutation realizes the finite supremum defining the diameter. -/
theorem exists_dist_eq_diam (n : ℕ) :
    ∃ σ : Perm (Fin n), OMA.S_oeis_a186144.dist n σ = diam n := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (OMA.S_oeis_a186144.dist n)
  exact ⟨σ, hσ.symm⟩

variable {n D : ℕ}

/-- Apply a threshold on inverse permutations to any diameter witness. -/
theorem threshold_of_dist_eq_diam (hD : D ≤ diam n) {σ : Perm (Fin n)}
    (hσ : OMA.S_oeis_a186144.dist n σ = diam n) :
    D ≤ OMA.S_oeis_a186144.dist n (σ⁻¹)⁻¹ := by
  rw [inv_inv, hσ]
  exact hD

/-- Uniqueness above the threshold suffices even without knowing the diameter exactly. -/
theorem a_eq_one_of_unique (hD : D ≤ diam n)
    (unique : ∀ p r : Perm (Fin n), D ≤ OMA.S_oeis_a186144.dist n p⁻¹ →
      D ≤ OMA.S_oeis_a186144.dist n r⁻¹ → p = r) :
    a n = 1 := by
  obtain ⟨σ, hσ⟩ := exists_dist_eq_diam n
  unfold a
  refine Finset.card_eq_one.mpr ⟨σ, ?_⟩
  apply Finset.ext
  intro ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hρ
    exact inv_injective (unique ρ⁻¹ σ⁻¹ (threshold_of_dist_eq_diam hD hρ)
      (threshold_of_dist_eq_diam hD hσ))
  · rintro rfl
    exact hσ

/-- Reflection supplies a second maximizer in the opposite class. Uniqueness within
each class then exhausts the permutations counted by A186144. -/
theorem a_eq_two_of_opposite (hn : 4 < n) (hD : D ≤ diam n) (P : Perm (Fin n) → Prop)
    (unique : ∀ p r : Perm (Fin n), D ≤ OMA.S_oeis_a186144.dist n p⁻¹ →
      D ≤ OMA.S_oeis_a186144.dist n r⁻¹ → (P p ↔ P r) → p = r)
    (opp : ∀ p : Perm (Fin n), D ≤ OMA.S_oeis_a186144.dist n p⁻¹ →
      (P (J n * p⁻¹ * J n) ↔ ¬ P p)) :
    a n = 2 := by
  obtain ⟨σ, hσ⟩ := exists_dist_eq_diam n
  let τ := J n * σ⁻¹ * J n
  have hτ : OMA.S_oeis_a186144.dist n τ = diam n :=
    (dist_reflected_inv hn σ).trans hσ
  have flip : P τ⁻¹ ↔ ¬ P σ⁻¹ := by
    simpa only [τ, mul_inv_rev, J_inv, inv_inv, mul_assoc] using
      opp σ⁻¹ (threshold_of_dist_eq_diam hD hσ)
  have ne : σ ≠ τ := by
    intro he
    rw [← he] at flip
    exact iff_not_self flip
  unfold a
  refine Finset.card_eq_two.mpr ⟨σ, τ, ne, ?_⟩
  apply Finset.ext
  intro ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hρ
    have hr := threshold_of_dist_eq_diam hD hρ
    by_cases h : P σ⁻¹ ↔ P ρ⁻¹
    · exact Or.inl (inv_injective (unique ρ⁻¹ σ⁻¹ hr (threshold_of_dist_eq_diam hD hσ)
        h.symm))
    · exact Or.inr (inv_injective (unique ρ⁻¹ τ⁻¹ hr (threshold_of_dist_eq_diam hD hτ)
        ((not_iff.mp h).symm.trans flip.symm)))
  · rintro (rfl | rfl)
    · exact hσ
    · exact hτ

end LX

-- OddCount
namespace LX

open OMA.S_oeis_a186144

/-- Classification and a lower bound on the diameter are sufficient.
Reversing a shortest word switches the two endpoints, so neither of the
two putative antipodes needs a separate lower-bound proof. -/
theorem odd_of_classification {m n D : ℕ} (hm : 3 ≤ m) (size : n = 2*m+1)
    (lower : D ≤ diam n)
    (rows : ∀ p : Equiv.Perm (Fin n), D ≤ OMA.S_oeis_a186144.dist n p⁻¹ → oddRow m p) :
    a n = 2 := by
  have hn : 4 < n := by omega
  apply a_eq_two_of_opposite hn lower (fun p => tab p (m+2) 2 = 2)
  · exact fun p r hp hr same => oddRow_unique hm size (rows p hp) (rows r hr) same
  intro p hp
  have he := oddRow_ends hm size (rows p hp)
  have hd : D ≤ OMA.S_oeis_a186144.dist n (J n * p⁻¹ * J n)⁻¹ := by
    have eq := dist_reflected_inv hn p⁻¹
    simp only [mul_inv_rev, inv_inv, J_inv, mul_assoc] at eq ⊢
    exact hp.trans_eq eq.symm
  have he' := oddRow_ends hm size (rows _ hd)
  constructor
  · intro h k
    exact (he'.mp h) (tab_reflect_two p hm size k)
  · intro h
    exact tab_reflect_mid p hm size (not_not.mp (fun h' => h (he.mpr h')))

end LX

-- Gap
namespace LX

open Finset

variable {n : ℕ}

/-- A fixed position past the gap comes from an unwrapped backward arrow. -/
theorem tab_rep_iff (p : Equiv.Perm (Fin n)) (g i : ℕ)
    (pg : 0 < g) (gn : g < n) (hi : i < n) :
    (g < i ∧ tab p g i = i) ↔
      0 < tab p 0 i ∧ tab p 0 i < i ∧ i - tab p 0 i = g := by
  have step := tab_shift p 0 g i (by omega) hi
  rw [Nat.zero_add] at step
  rw [step]
  have bound := tab_bounded p 0 i hi
  by_cases small : tab p 0 i + g < n
  · rw [Nat.mod_eq_of_lt small]
    omega
  · have wrap : n ≤ tab p 0 i + g := by omega
    have lt : tab p 0 i + g - n < n := by omega
    rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt lt]
    omega

theorem tab_b_count (p : Equiv.Perm (Fin n)) (g : ℕ) (pg : 0 < g) (gn : g < n) :
    b p g = ((range n).filter (fun i => g < i ∧ tab p g i = i)).card := by
  simp only [b, card_eq_sum_ones, sum_filter]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => if g < i ∧ tab p g i = i then (1 : ℕ) else 0) n]
  refine sum_congr rfl ?_
  intro i _
  have rep := tab_rep_iff p g i.val pg gn i.isLt
  rw [tab_eq p 0 i.isLt] at rep
  simp only [q, Nat.add_zero, Nat.mod_eq_of_lt (p i).isLt] at rep
  simp only [rep]

theorem tab_b_unique (p : Equiv.Perm (Fin n)) (g : ℕ) (pg : 0 < g) (gn : g < n)
    (one : b p g ≤ 1) (i j : ℕ) (gi : g < i) (hi : i < n) (gj : g < j) (hj : j < n)
    (fi : tab p g i = i) (fj : tab p g j = j) : i = j := by
  rw [tab_b_count p g pg gn] at one
  exact card_le_one.mp one i (mem_filter.mpr ⟨mem_range.mpr hi, gi, fi⟩)
    j (mem_filter.mpr ⟨mem_range.mpr hj, gj, fj⟩)

theorem tab_b_zero_iff (p : Equiv.Perm (Fin n)) (g : ℕ) (pg : 0 < g) (gn : g < n) :
    b p g = 0 ↔ ∀ i, g < i → i < n → tab p g i ≠ i := by
  constructor
  · intro zero i gi hi fi
    have pos := (tab_rep p g pg gn).mpr ⟨i, gi, hi, fi⟩
    omega
  · intro none
    by_contra ne
    obtain ⟨i, gi, hi, fi⟩ := (tab_rep p g pg gn).mp (Nat.pos_of_ne_zero ne)
    exact none i gi hi fi

theorem tab_f_pos_iff (p : Equiv.Perm (Fin n)) (g : ℕ) :
    0 < f p g ↔ ∃ i, i < n ∧ tab p g i = i := by
  rw [tab_count, card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_range]

theorem tab_f_zero_iff (p : Equiv.Perm (Fin n)) (g : ℕ) :
    f p g = 0 ↔ ∀ i, i < n → tab p g i ≠ i := by
  constructor
  · intro zero i hi fi
    have pos := (tab_f_pos_iff p g).mpr ⟨i, hi, fi⟩
    omega
  · intro none
    by_contra ne
    obtain ⟨i, hi, fi⟩ := (tab_f_pos_iff p g).mp (Nat.pos_of_ne_zero ne)
    exact none i hi fi

theorem tab_f_unique (p : Equiv.Perm (Fin n)) (g : ℕ) (one : f p g ≤ 1)
    (i j : ℕ) (hi : i < n) (hj : j < n)
    (fi : tab p g i = i) (fj : tab p g j = j) : i = j := by
  rw [tab_count] at one
  exact card_le_one.mp one i (mem_filter.mpr ⟨mem_range.mpr hi, fi⟩)
    j (mem_filter.mpr ⟨mem_range.mpr hj, fj⟩)

/-- A second occurrence must lie outside any one specified position. -/
theorem tab_f_other (p : Equiv.Perm (Fin n)) (g : ℕ) (many : 1 < f p g) (i : ℕ) :
    ∃ j, j < n ∧ tab p g j = j ∧ j ≠ i := by
  rw [tab_count] at many
  by_contra none
  have same (j : ℕ) (hj : j ∈ (range n).filter (fun k => tab p g k = k)) : j = i := by
    obtain ⟨hj, fj⟩ := mem_filter.mp hj
    by_contra ne
    exact none ⟨j, mem_range.mp hj, fj, ne⟩
  exact (not_le_of_gt many) (card_le_one.mpr fun j hj k hk => (same j hj).trans (same k hk).symm)

theorem tab_unit_iff (p : Equiv.Perm (Fin n)) (g i : ℕ) (gn : g + 1 < n) (hi : i < n) :
    tab p g i = i ↔ tab p (g + 1) i = (i + 1) % n := by
  rw [tab_shift p g 1 i gn hi]
  constructor
  · intro e
    rw [e]
  · intro e
    have h : tab p g i + 1 ≡ i + 1 [MOD n] := e
    exact (Nat.ModEq.add_right_cancel' 1 h).eq_of_lt_of_lt (tab_bounded p g i hi) hi

theorem tab_unit_nowrap_iff (p : Equiv.Perm (Fin n)) (g i : ℕ)
    (gn : g + 1 < n) (hi : i + 1 < n) :
    tab p g i = i ↔ tab p (g + 1) i = i + 1 := by
  rw [tab_unit_iff p g i gn (by omega), Nat.mod_eq_of_lt hi]

theorem tab_height_sum (p : Equiv.Perm (Fin n)) (g : ℕ) :
    (∑ i ∈ range n, if tab p g i < i then 1 else 0) = H p g := by
  rw [tab_height, card_eq_sum_ones, sum_filter]

/-- A list of distinct witnesses with the full count exhausts the predicate. -/
theorem mem_of_card_eq_filter (P : ℕ → Prop) [DecidablePred P] (s : Finset ℕ)
    (size : s.card = ((range n).filter P).card)
    (good : ∀ i ∈ s, i < n ∧ P i) (i : ℕ) (hi : i < n) (pi : P i) : i ∈ s := by
  have sub : s ⊆ (range n).filter P := by
    intro j hj
    obtain ⟨jn, pj⟩ := good j hj
    exact mem_filter.mpr ⟨mem_range.mpr jn, pj⟩
  rw [eq_of_subset_of_card_le sub size.ge]
  exact mem_filter.mpr ⟨mem_range.mpr hi, pi⟩

theorem tab_backward_mem (p : Equiv.Perm (Fin n)) (g : ℕ) (s : Finset ℕ)
    (size : s.card = H p g) (back : ∀ i ∈ s, i < n ∧ tab p g i < i)
    (i : ℕ) (hi : i < n) (bi : tab p g i < i) : i ∈ s := by
  rw [tab_height] at size
  exact mem_of_card_eq_filter (fun j => tab p g j < j) s size back i hi bi

end LX

-- Seven
namespace LX
open Finset

/-- In degree seven the suffix beyond the outer arc is empty. The only
possible triple would send 5 to 2, 3, or 4. Each option repeats an
excluded gap. -/
theorem seven_no_triple (q : ℕ → ℕ)
    (bounded : ∀ i, i < 7 → q i < 7)
    (inj : ∀ i j, i < 7 → j < 7 → q i = q j → i = j)
    (zero : q 0 = 6) (one : q 1 = 5) (six : q 6 = 0)
    (gap0 : q 3 ≠ 1) (gap1 : q 4 ≠ 1) (gap1' : q 5 ≠ 2)
    (fixed : ((range 7).filter (fun i => q i = i)).card = 2) : False := by
  have inside (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 5) : 1 ≤ q i ∧ q i ≤ 4 := by
    have b := bounded i (by omega)
    have n0 : q i ≠ 0 := fun e => (show i ≠ 6 by omega) (inj i 6 (by omega) (by omega) (e.trans six.symm))
    have n5 : q i ≠ 5 := fun e => (show i ≠ 1 by omega) (inj i 1 (by omega) (by omega) (e.trans one.symm))
    have n6 : q i ≠ 6 := fun e => (show i ≠ 0 by omega) (inj i 0 (by omega) (by omega) (e.trans zero.symm))
    omega
  have v2 := inside 2 (by omega) (by omega)
  have v3 := inside 3 (by omega) (by omega)
  have v4 := inside 4 (by omega) (by omega)
  have v5 := inside 5 (by omega) (by omega)
  have sep (i j : ℕ) (ij : i < j) (j7 : j < 7) : q i ≠ q j :=
    fun e => ij.ne (inj i j (by omega) j7 e)
  have a23 := sep 2 3 (by omega) (by omega)
  have a24 := sep 2 4 (by omega) (by omega)
  have a25 := sep 2 5 (by omega) (by omega)
  have a34 := sep 3 4 (by omega) (by omega)
  have a35 := sep 3 5 (by omega) (by omega)
  have a45 := sep 4 5 (by omega) (by omega)
  rw [card_eq_sum_ones, sum_filter, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero] at fixed
  have ne5 : q 5 ≠ 5 := by omega
  simp [zero, one, six, ne5] at fixed
  split_ifs at fixed <;> omega

end LX

-- Periodic
namespace LX
open Finset
variable {n : ℕ}

theorem tab_offset_iff (p : Equiv.Perm (Fin n)) (g t i : ℕ)
    (gn : g+t < n) (hi : i < n) :
    tab p g i = i ↔ tab p (g+t) i = (i+t)%n := by
  rw [tab_shift p g t i gn hi]
  constructor
  · intro e
    rw [e]
  · intro e
    have h : tab p g i + t ≡ i + t [MOD n] := e
    exact (Nat.ModEq.add_right_cancel' t h).eq_of_lt_of_lt (tab_bounded p g i hi) hi

theorem height_wrap (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    H p 0 + f p 0 = H p (n-1) + 1 := by
  have e := height_step p hn (n-1)
  rw [show n-1+1=n by omega] at e
  have per : q p n = q p 0 := by
    funext i
    simp only [q, Nat.add_mod_right, Nat.add_zero]
  simpa only [H,f,per] using e

theorem tab_seven (p : Equiv.Perm (Fin 7))
    (zero : tab p 5 0 = 6) (one : tab p 5 1 = 5) (six : tab p 5 6 = 0)
    (swap : tab p 0 1 = 0) (none : f p 0 = 0) (single : f p 1 = 1)
    (fixed : f p 5 = 2) : False := by
  have no0 := (tab_f_zero_iff p 0).mp none 3 (by decide)
  have at1 : tab p 1 1 = 1 := by
    have e := tab_shift p 0 1 1 (by decide) (by decide)
    rw [swap] at e
    exact e
  have no1 (i : ℕ) (hi : i < 7) (ne : i ≠ 1) : tab p 1 i ≠ i :=
    fun e => ne (tab_f_unique p 1 single.le i 1 hi (by decide) e at1)
  apply seven_no_triple _ (tab_bounded p 5) (tab_inj p 5) zero one six
  · exact fun h => no0 ((tab_offset_iff p 0 5 3 (by decide) (by decide)).mpr h)
  · exact fun h => no1 4 (by decide) (by decide)
      ((tab_offset_iff p 1 4 4 (by decide) (by decide)).mpr h)
  · exact fun h => no1 5 (by decide) (by decide)
      ((tab_offset_iff p 1 4 5 (by decide) (by decide)).mpr h)
  · rw [← tab_count]
    exact fixed

end LX

-- Arcs
namespace LX

open Finset

variable {n : ℕ}

/-- An invariant finite subset of the row contains a preimage of each of its labels. -/
theorem arc_preimage (q : ℕ → ℕ)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (s : Finset ℕ) (small : ∀ i ∈ s, i < n) (closed : ∀ i ∈ s, q i ∈ s)
    (y : ℕ) (hy : y ∈ s) : ∃ x ∈ s, q x = y := by
  have hi : Set.InjOn q (↑s : Set ℕ) :=
    fun i h j k => inj i j (small i h) (small j k)
  have he : s.image q = s := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
    intro z hz
    obtain ⟨i, h, rfl⟩ := mem_image.mp hz
    exact closed i h
  exact mem_image.mp (show y ∈ s.image q by rw [he]; exact hy)

/-- In the absence of either kind of crossing, a forward arc bounds an
invariant closed interval. -/
theorem forward_arc_maps (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (nb : ∀ i j, i < j → j < n → q i < q j → q j < i → False)
    {a b : ℕ} (ab : a < b) (bn : b < n) (qa : q a = b) :
    ∀ i, a ≤ i → i ≤ b → a ≤ q i ∧ q i ≤ b := by
  intro i ai ib
  by_cases e : i = a
  · rw [e, qa]
    exact ⟨ab.le, le_rfl⟩
  have lt : a < i := by omega
  refine ⟨?_, ?_⟩
  · by_contra low
    -- An escape below a would force all labels in [a,i) to have preimages in (a,i).
    have sub : Ico a i ⊆ (Ioo a i).image q := by
      intro y hy
      obtain ⟨ay, yi⟩ := mem_Ico.mp hy
      obtain ⟨x, hx, qx⟩ := arc_preimage q inj (range n)
        (fun _ h => mem_range.mp h) (fun j h => mem_range.mpr (bounded j (mem_range.mp h)))
        y (mem_range.mpr (by omega))
      have xn := mem_range.mp hx
      refine mem_image.mpr ⟨x, mem_Ioo.mpr ⟨?_, ?_⟩, qx⟩
      · have ne : x ≠ a := by
          intro h
          rw [h, qa] at qx
          omega
        by_contra h
        exact nf x a (by omega) (by omega) (by omega) (by omega)
      · have ne : x ≠ i := by
          intro h
          rw [h] at qx
          omega
        by_contra h
        exact nb i x (by omega) xn (by omega) (by omega)
    have count := (card_le_card sub).trans card_image_le
    rw [Nat.card_Ico, Nat.card_Ioo] at count
    omega
  · by_contra high
    exact nf a i lt (by omega) (by omega) (by omega)

/-- A vertex inside a backward arc must map strictly above its lower endpoint. -/
theorem backward_arc_lower (q : ℕ → ℕ)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nb : ∀ i j, i < j → j < n → q i < q j → q j < i → False)
    {c t : ℕ} (cn : c < n) (qc : q c = t) :
    ∀ i, t < i → i < c → t < q i := by
  intro i ti ic
  have ne : q i ≠ q c := fun e => ic.ne (inj i c (ic.trans cn) cn e)
  by_contra low
  exact nb i c ic cn (by omega) (by omega)

/-- The backward arc leaving the top of a forward arc has invariant interior. -/
theorem backward_arc_maps (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (nb : ∀ i j, i < j → j < n → q i < q j → q j < i → False)
    {a b : ℕ} (ab : a < b) (bn : b < n) (qa : q a = b) :
    ∀ i, q b < i → i < b → q b < q i ∧ q i < b := by
  intro i ti ib
  have maps := forward_arc_maps q bounded inj nf nb ab bn qa
  have atb := (maps b ab.le le_rfl).1
  have ai := lt_of_le_of_lt atb ti
  have cap := (maps i ai.le ib.le).2
  have ne : q a ≠ q i := fun e => ai.ne (inj a i (ab.trans bn) (ib.trans bn) e)
  exact ⟨backward_arc_lower q inj nb bn rfl i ti ib, by omega⟩

/-- Unless the endpoints of a forward arc are paired, the next two arrows
from the upper endpoint descend strictly. -/
theorem forward_arc_descent (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (nb : ∀ i j, i < j → j < n → q i < q j → q j < i → False)
    {a b : ℕ} (ab : a < b) (bn : b < n) (qa : q a = b) (h : a < q b) :
    q (q b) < q b := by
  have maps := forward_arc_maps q bounded inj nf nb ab bn qa
  have cap := (maps b ab.le le_rfl).2
  have ne : q a ≠ q b := fun e => ab.ne (inj a b (ab.trans bn) bn e)
  have tb : q b < b := by omega
  have cap' := (maps (q b) h.le tb.le).2
  have tn := tb.trans bn
  have left : q (q b) ≠ q b := fun e => tb.ne (inj (q b) b tn bn e)
  have right : q a ≠ q (q b) := fun e => h.ne (inj a (q b) (ab.trans bn) tn e)
  by_contra high
  -- Every interior label is already used by an interior vertex.
  have closed : ∀ i ∈ Ioo (q b) b, q i ∈ Ioo (q b) b := by
    intro i hi
    obtain ⟨ti, ib⟩ := mem_Ioo.mp hi
    exact mem_Ioo.mpr (backward_arc_maps q bounded inj nf nb ab bn qa i ti ib)
  obtain ⟨x, hx, qx⟩ := arc_preimage q inj (Ioo (q b) b)
    (fun _ hi => (mem_Ioo.mp hi).2.trans bn) closed (q (q b))
    (mem_Ioo.mpr ⟨by omega, by omega⟩)
  obtain ⟨tx, xb⟩ := mem_Ioo.mp hx
  exact tx.ne (inj x (q b) (xb.trans bn) tn qx).symm

end LX

-- Excess
namespace LX

open Finset

variable {n : ℕ}

/-- A second forward arrow would touch the first one. The endpoint cannot
be fixed either, since it already has a different preimage. -/
theorem forward_to_backward (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (i : ℕ) (hi : i < n) (fwd : i < q i) : q (q i) < q i := by
  have stop : ¬ q i < q (q i) := nf i (q i) fwd (bounded i hi) le_rfl
  have ne : q i ≠ q (q i) := fun e => fwd.ne (inj i (q i) hi (bounded i hi) e)
  omega

/-- Count backward arrows twice, once at their source and once at the
predecessor of their source. Each nonfixed vertex contributes one, with
one extra contribution precisely at a double descent. -/
theorem excess_eq (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False) :
    2 * ((range n).filter (fun i => q i < i)).card +
      ((range n).filter (fun i => q i = i)).card =
    n + ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card := by
  have reindex : (∑ i ∈ range n, if q (q i) < q i then (1 : ℕ) else 0) =
      ∑ i ∈ range n, if q i < i then (1 : ℕ) else 0 := by
    have hi : Set.InjOn q (↑(range n) : Set ℕ) :=
      fun i hi j hj => inj i j (mem_range.mp hi) (mem_range.mp hj)
    have he : (range n).image q = range n := by
      refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
      intro x hx
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (bounded i (mem_range.mp hi'))
    rw [← sum_image (f := fun i => if q i < i then (1 : ℕ) else 0) hi, he]
  have total : (∑ i ∈ range n, ((if q i < i then (1 : ℕ) else 0) +
      (if q (q i) < q i then 1 else 0) + (if q i = i then 1 else 0))) =
      ∑ i ∈ range n, (1 + (if q i < i ∧ q (q i) < q i then (1 : ℕ) else 0)) := by
    refine sum_congr rfl ?_
    intro i hi
    by_cases fixed : q i = i
    · simp [fixed]
    by_cases back : q i < i
    · simp [back, fixed]
    have next := forward_to_backward q bounded inj nf i (mem_range.mp hi) (by omega)
    simp [back, fixed, next]
  rw [sum_add_distrib, sum_add_distrib, reindex, sum_add_distrib,
    ← card_eq_sum_ones, card_range] at total
  simp only [two_mul, card_eq_sum_ones, sum_filter]
  exact total

theorem excess_le_one (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (le : 2 * ((range n).filter (fun i => q i < i)).card +
      ((range n).filter (fun i => q i = i)).card ≤ n + 1) :
    ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card ≤ 1 := by
  rw [excess_eq q bounded inj nf] at le
  exact Nat.le_of_add_le_add_left le

theorem excess_zero (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (eq : 2 * ((range n).filter (fun i => q i < i)).card +
      ((range n).filter (fun i => q i = i)).card = n) :
    ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card = 0 := by
  rw [excess_eq q bounded inj nf] at eq
  omega

theorem double_descent_unique (q : ℕ → ℕ)
    (one : ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card ≤ 1)
    (i j : ℕ) (hi : i < n) (hj : j < n)
    (bi : q i < i) (bbi : q (q i) < q i)
    (bj : q j < j) (bbj : q (q j) < q j) : i = j :=
  card_le_one.mp one i (mem_filter.mpr ⟨mem_range.mpr hi, bi, bbi⟩)
    j (mem_filter.mpr ⟨mem_range.mpr hj, bj, bbj⟩)

theorem no_double_descent (q : ℕ → ℕ)
    (zero : ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card = 0)
    (i : ℕ) (hi : i < n) (bi : q i < i) (bbi : q (q i) < q i) : False := by
  have pos : 0 < ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, bi, bbi⟩⟩
  omega

/-- The three possibilities at the critical odd gap. The last count is
zero for the two matching cases and one for the possible triple. -/
theorem critical_excess_cases (q : ℕ → ℕ) {m h f prev : ℕ}
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (size : n = 2 * m + 1)
    (height : h = ((range n).filter (fun i => q i < i)).card)
    (fixed : f = ((range n).filter (fun i => q i = i)).card)
    (hlo : m - 1 ≤ h) (hhi : h ≤ m) (step : f + h = prev + 1)
    (plo : m ≤ prev) (phi : prev ≤ m + 1) :
    (h = m - 1 ∧ f = 3 ∧ prev = m + 1 ∧
      ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card = 0) ∨
    (h = m ∧ f = 1 ∧ prev = m ∧
      ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card = 0) ∨
    (h = m ∧ f = 2 ∧ prev = m + 1 ∧
      ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card = 1) := by
  have count := excess_eq q bounded inj nf
  rw [← height, ← fixed] at count
  by_cases hm : h = m
  · right
    by_cases pm : prev = m
    · left
      omega
    · right
      omega
  · left
    omega

end LX

-- Matching
namespace LX

open Finset

variable {n C : ℕ}

/-- With no double descent, every forward arc is paired. Each descending
vertex has a forward predecessor, so the whole permutation is an involution. -/
theorem no_excess_involution (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (nb : ∀ i j, i < j → j < n → q i < q j → q j < i → False)
    (zero : ((range n).filter (fun i => q i < i ∧ q (q i) < q i)).card = 0) :
    ∀ i, i < n → q (q i) = i := by
  have pair : ∀ a, a < n → a ≤ q a → q (q a) = a := by
    intro a ha h
    rcases h.eq_or_lt with e | fwd
    · exact (congrArg q e.symm).trans e.symm
    have bn := bounded a ha
    have lower := (forward_arc_maps q bounded inj nf nb fwd bn rfl (q a) fwd.le le_rfl).1
    by_contra ne
    exact no_double_descent q zero (q a) bn (forward_to_backward q bounded inj nf a ha fwd)
      (forward_arc_descent q bounded inj nf nb fwd bn rfl (by omega))
  intro i hi
  by_cases h : i ≤ q i
  · exact pair i hi h
  obtain ⟨x, hx, qx⟩ := arc_preimage q inj (range n)
    (fun _ h => mem_range.mp h) (fun j h => mem_range.mpr (bounded j (mem_range.mp h)))
    i (mem_range.mpr hi)
  have xn := mem_range.mp hx
  have up : x ≤ q x := by
    by_contra down
    exact no_double_descent q zero x xn (by omega) (by rw [qx]; omega)
  have back := pair x xn up
  rw [qx] at back
  rw [back, qx]

/-- Two consecutive nested forward arcs force the outer pair and leave
the suffix invariant, even if there are double descents elsewhere. -/
theorem outer_pair (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (nb : ∀ i j, i < j → j < n → q i < q j → q j < i → False)
    (hc : 1 < C) (hn : C + 1 < n) (zero : q 0 = C + 1) (one : q 1 = C) :
    q (C + 1) = 0 ∧ ∀ i, C + 2 ≤ i → i < n → C + 2 ≤ q i := by
  have maps := forward_arc_maps q bounded inj nf nb hc (by omega) one
  have closed : ∀ i ∈ Icc 1 C, q i ∈ Icc 1 C := by
    intro i hi
    obtain ⟨lo, hi'⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr (maps i lo hi')
  have outside : ∀ i, C < i → i < n → q i = 0 ∨ C + 2 ≤ q i := by
    intro i ci hi
    have ne : q i ≠ C + 1 := by
      intro e
      have := inj i 0 hi (by omega) (e.trans zero.symm)
      omega
    by_contra h
    obtain ⟨x, hx, qx⟩ := arc_preimage q inj (Icc 1 C)
      (fun _ hj => lt_of_le_of_lt (mem_Icc.mp hj).2 (by omega)) closed (q i)
      (mem_Icc.mpr ⟨by omega, by omega⟩)
    have xc := (mem_Icc.mp hx).2
    exact (lt_of_le_of_lt xc ci).ne (inj x i (by omega) hi qx)
  have back : q (C + 1) = 0 := by
    have desc := forward_to_backward q bounded inj nf 0 (by omega) (by omega)
    rw [zero] at desc
    exact (outside (C + 1) (by omega) hn).resolve_right (by omega)
  refine ⟨back, ?_⟩
  intro i ci hi
  apply (outside i (by omega) hi).resolve_left
  intro e
  have := inj i (C + 1) hi hn (e.trans back.symm)
  omega

end LX

-- Innermost
namespace LX

/-- In a nonempty invariant suffix with no fixed points or forward unit
arrows, the last forward arrow encloses two consecutive unit descents. -/
theorem innermost_descents (q : ℕ → ℕ) {a n : ℕ} (an : a < n)
    (maps : ∀ i, a ≤ i → i < n → a ≤ q i ∧ q i < n)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (nf : ∀ i j, i < j → j < n → j ≤ q i → q i < q j → False)
    (nb : ∀ i j, i < j → j < n → q i < q j → q j < i → False)
    (nofix : ∀ i, a ≤ i → i < n → q i ≠ i)
    (nounit : ∀ i, a ≤ i → i < n → q i ≠ i + 1) :
    ∃ i, a < i ∧ i + 1 < n ∧ q i + 1 = i ∧ q (i + 1) = i := by
  let s := (Finset.Ico a n).filter (fun i => i ≤ q i)
  have ne : s.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, an⟩, (maps a le_rfl an).1⟩⟩
  let k := s.max' ne
  have hk : k ∈ s := s.max'_mem ne
  obtain ⟨hkn, fwd⟩ := Finset.mem_filter.mp hk
  obtain ⟨ak, kn⟩ := Finset.mem_Ico.mp hkn
  have long : k + 2 ≤ q k := by
    have h₁ := nofix k ak kn
    have h₂ := nounit k ak kn
    omega
  have top := bounded k kn
  have arc := forward_arc_maps q bounded inj nf nb (show k < q k by omega) top rfl
  have back : ∀ j, k < j → j ≤ q k → k ≤ q j ∧ q j < j := by
    intro j kj jt
    refine ⟨(arc j kj.le jt).1, ?_⟩
    by_contra h
    have hj : j ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ak.trans kj.le, jt.trans_lt top⟩,
        le_of_not_gt h⟩
    exact kj.not_ge (show j ≤ k from s.le_max' j hj)
  obtain ⟨lo₁, hi₁⟩ := back (k + 1) (by omega) (by omega)
  obtain ⟨lo₂, hi₂⟩ := back (k + 2) (by omega) long
  have diff : q (k + 1) ≠ q (k + 2) := by
    intro e
    have eq := inj (k + 1) (k + 2) (by omega) (by omega) e
    omega
  exact ⟨k + 1, by omega, by omega, by omega, by change q (k+2) = k+1; omega⟩

end LX

-- Nesting
namespace LX

/-- Every forward arc of a noncrossing involution encloses a fixed point
or a pair of consecutive vertices. The arc itself may be the witness. -/
theorem short_in_arc (q : ℕ → ℕ) {a b : ℕ}
    (maps : ∀ i, a ≤ i → i ≤ b → a ≤ q i ∧ q i ≤ b)
    (inv : ∀ i, a ≤ i → i ≤ b → q (q i) = i)
    (nc : ∀ i j, a ≤ i → i < j → j < q i → q i < q j → j ≤ b → False)
    (l : ℕ) (al : a ≤ l) (lb : l ≤ b) (fwd : l ≤ q l) :
    ∃ i, l ≤ i ∧ i ≤ q l ∧ i ≤ q i ∧ q i ≤ i + 1 := by
  let s := (Finset.Icc l (q l)).filter (fun i => i ≤ q i ∧ q i ≤ q l)
  have ne : s.Nonempty :=
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, fwd⟩, fwd, le_rfl⟩⟩
  let i := s.max' ne
  have hi : i ∈ s := s.max'_mem ne
  obtain ⟨hi', fi, qi⟩ := Finset.mem_filter.mp hi
  obtain ⟨li, il⟩ := Finset.mem_Icc.mp hi'
  refine ⟨i, li, il, fi, ?_⟩
  by_contra long
  -- A longer arc would enclose another forward arc starting at i + 1.
  have qlb := (maps l al lb).2
  have ab' := maps (i + 1) (by omega) (by omega)
  have back := inv (i + 1) (by omega) (by omega)
  have next : i + 1 ≤ q (i + 1) := by
    by_contra h
    have hne : q (i + 1) ≠ i := by
      intro e
      rw [e] at back
      omega
    exact nc (q (i + 1)) i ab'.1 (by omega) (by omega) (by omega) (by omega)
  have cap : q (i + 1) ≤ q i := by
    by_contra h
    exact nc i (i + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : i + 1 ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, next, cap.trans qi⟩
  have hmax : i + 1 ≤ i := s.le_max' (i + 1) hs
  omega

/-- A noncrossing involution with at most one fixed point or forward
unit arc in total is the reflection of its interval. -/
theorem nested (q : ℕ → ℕ) {a b : ℕ}
    (maps : ∀ i, a ≤ i → i ≤ b → a ≤ q i ∧ q i ≤ b)
    (inv : ∀ i, a ≤ i → i ≤ b → q (q i) = i)
    (nc : ∀ i j, a ≤ i → i < j → j < q i → q i < q j → j ≤ b → False)
    (one : ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b →
      i ≤ q i → q i ≤ i + 1 → j ≤ q j → q j ≤ j + 1 → i = j) :
    ∀ i, a ≤ i → i ≤ b → q i + i = a + b := by
  -- In an invariant subinterval the endpoint arcs must meet.
  have ends : ∀ l r, a ≤ l → l ≤ r → r ≤ b → l ≤ q l → q l ≤ r →
      l ≤ q r → q r ≤ r → q l = r := by
    intro l r al lr rb fl qlr lqr fr
    have back := inv r (by omega) rb
    by_contra h
    have sep : q l < q r := by
      have ne₁ : q r ≠ l := by
        intro e
        rw [e] at back
        exact h back
      have ne₂ : q r ≠ q l := by
        intro e
        rw [e, inv l al (by omega)] at back
        omega
      by_contra h'
      exact nc l (q r) al (by omega) (by omega) (by omega) (by omega)
    obtain ⟨i, li, il, fi, si⟩ := short_in_arc q maps inv nc l al (by omega) fl
    obtain ⟨j, rj, jr, fj, sj⟩ :=
      short_in_arc q maps inv nc (q r) (by omega) (by omega) (by omega)
    have eq := one i j (by omega) (by omega) (by omega) (by omega) fi si fj sj
    omega
  -- Strip off both endpoints and apply the same argument to the interior.
  suffices aux : ∀ k l r : ℕ, a ≤ l → r ≤ b → r ≤ l + k →
      (∀ x, l ≤ x → x ≤ r → l ≤ q x ∧ q x ≤ r) →
      ∀ i, l ≤ i → i ≤ r → q i + i = l + r from
    aux b a b le_rfl le_rfl (by omega) maps
  intro k
  induction k with
  | zero =>
    intro l r al rb width closed i li ir
    have hi := closed i li ir
    omega
  | succ k ih =>
    intro l r al rb width closed i li ir
    obtain ⟨fl, qlr⟩ := closed l le_rfl (by omega)
    obtain ⟨lqr, fr⟩ := closed r (by omega) le_rfl
    have left := ends l r al (by omega) rb fl qlr lqr fr
    have right := inv l al (by omega)
    rw [left] at right
    by_cases hil : i = l
    · rw [hil, left, Nat.add_comm]
    by_cases hir : i = r
    · rw [hir, right]
    have inner : ∀ x, l + 1 ≤ x → x ≤ r - 1 → l + 1 ≤ q x ∧ q x ≤ r - 1 := by
      intro x lx xr
      have hx := closed x (by omega) (by omega)
      have back := inv x (by omega) (by omega)
      have nl : q x ≠ l := by
        intro e
        rw [e, left] at back
        omega
      have nr : q x ≠ r := by
        intro e
        rw [e, right] at back
        omega
      omega
    have hi := ih (l + 1) (r - 1) (by omega) (by omega) (by omega) inner i
      (by omega) (by omega)
    omega

end LX

-- Critical
namespace LX
open Finset

/-- Rigidity of the critical table. The suffix cannot support a triple:
a last forward arc among fixed-point-free vertices would force a repeated
unit descent. Once the table is an involution, there is at most one short
arc or fixed point in the suffix. -/
theorem critical_matching {n m : ℕ} (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1)
    (nf : ∀ i j, i < j → j < n → j ≤ tab p (m+2) i → tab p (m+2) i < tab p (m+2) j → False)
    (nb : ∀ i j, i < j → j < n → tab p (m+2) i < tab p (m+2) j → tab p (m+2) j < i → False)
    (zero : tab p (m+2) 0 = m+3) (one : tab p (m+2) 1 = m+2)
    (swap : tab p 0 1 = 0) (none : f p 0 = 0) (single : f p 1 = 1)
    (hlo : m-1 ≤ H p (m+2)) (hhi : H p (m+2) ≤ m)
    (prev : m ≤ H p (m+1) ∧ H p (m+1) ≤ m+1)
    (sat0 : H p (m+2) + b p (m+2) = m)
    (sat1 : H p (m+1) + b p (m+1) = m+1)
    (few : b p (m+3) ≤ 1) :
    ((H p (m+2) = m-1 ∧ f p (m+2) = 3 ∧ H p (m+1) = m+1) ∨
     (H p (m+2) = m ∧ f p (m+2) = 1 ∧ H p (m+1) = m)) ∧
    (∀ i, i < n → tab p (m+2) (tab p (m+2) i) = i) ∧
    tab p (m+2) (m+2) = 1 ∧ tab p (m+2) (m+3) = 0 ∧
    (∀ i, m+4 ≤ i → i < n → tab p (m+2) i + i = (m+4) + (n-1)) := by
  let Q := tab p (m+2)
  have bound := tab_bounded p (m+2)
  have inj := tab_inj p (m+2)
  obtain ⟨back,maps⟩ := outer_pair Q bound inj nf nb (by omega : 1 < m+2) (by omega) zero one
  have step : f p (m+2) + H p (m+2) = H p (m+1) + 1 :=
    (Nat.add_comm _ _).trans (height_step p (by omega) (m+1))
  have cs := critical_excess_cases Q bound inj nf size (tab_height p (m+2))
    (tab_count p (m+2)) hlo hhi step prev.1 prev.2
  have unit (i : ℕ) (hi : i < n) (eq : Q i = i+1) : tab p (m+1) i = i := by
    have qi : Q i < n := bound i hi
    exact (tab_unit_nowrap_iff p (m+1) i (by omega) (by omega)).mpr eq
  have descent (i : ℕ) (hi : i < n) (eq : Q i + 1 = i) : tab p (m+3) i = i := by
    have e := tab_shift p (m+2) 1 i (by omega) hi
    change tab p (m+3) i = (Q i + 1) % n at e
    rw [eq,Nat.mod_eq_of_lt hi] at e
    exact e
  have triple (hc : H p (m+2) = m) (fc : f p (m+2) = 2)
      (hp : H p (m+1) = m+1) : False := by
    by_cases small : m = 3
    · subst m
      subst n
      exact tab_seven p zero one back swap none single fc
    have nofix : ∀ i, m+4 ≤ i → i < n → Q i ≠ i := by
      intro i li hi
      exact (tab_b_zero_iff p (m+2) (by omega) (by omega)).mp (by omega) i (by omega) hi
    have nounit : ∀ i, m+4 ≤ i → i < n → Q i ≠ i+1 := by
      intro i li hi e
      exact (tab_b_zero_iff p (m+1) (by omega) (by omega)).mp (by omega)
        i (by omega) hi (unit i hi e)
    obtain ⟨i,li,hi,di,dj⟩ := innermost_descents Q (by omega : m+4 < n)
      (fun i l h => ⟨maps i l h,bound i h⟩) bound inj nf nb nofix nounit
    have eq := tab_b_unique p (m+3) (by omega) (by omega) few i (i+1)
      (by omega) (by omega) (by omega) hi (descent i (by omega) di) (descent (i+1) hi (by omega))
    omega
  have reduced :
      ((H p (m+2) = m-1 ∧ f p (m+2) = 3 ∧ H p (m+1) = m+1) ∨
       (H p (m+2) = m ∧ f p (m+2) = 1 ∧ H p (m+1) = m)) ∧
      ((range n).filter (fun i => Q i < i ∧ Q (Q i) < Q i)).card = 0 := by
    rcases cs with ⟨h,c,u,d⟩ | ⟨h,c,u,d⟩ | ⟨h,c,u,_⟩
    · exact ⟨Or.inl ⟨h,c,u⟩,d⟩
    · exact ⟨Or.inr ⟨h,c,u⟩,d⟩
    · exact (triple h c u).elim
  have inv := no_excess_involution Q bound inj nf nb reduced.2
  have partner := inv 1 (by omega)
  change Q 1 = m+2 at one
  rw [one] at partner
  refine ⟨reduced.1, inv, partner, back, ?_⟩
  have cost : b p (m+2) + b p (m+1) = 1 := by
    rcases reduced.1 with h | h <;> omega
  have short : ∀ i j, m+4 ≤ i → i < n → m+4 ≤ j → j < n →
      i ≤ Q i → Q i ≤ i+1 → j ≤ Q j → Q j ≤ j+1 → i = j := by
    intro i j mi hi mj hj li ui lj uj
    by_cases e : b p (m+2) = 0
    · have nf' := (tab_b_zero_iff p (m+2) (by omega) (by omega)).mp e
      have ni : Q i ≠ i := nf' i (by omega) hi
      have nj : Q j ≠ j := nf' j (by omega) hj
      exact tab_b_unique p (m+1) (by omega) (by omega) (by omega) i j (by omega)
        hi (by omega) hj (unit i hi (by omega)) (unit j hj (by omega))
    have nu := (tab_b_zero_iff p (m+1) (by omega) (by omega)).mp (by omega)
    have ni : Q i ≠ i+1 := fun x => nu i (by omega) hi (unit i hi x)
    have nj : Q j ≠ j+1 := fun x => nu j (by omega) hj (unit j hj x)
    exact tab_b_unique p (m+2) (by omega) (by omega) (by omega) i j (by omega)
      hi (by omega) hj (show Q i = i by omega) (show Q j = j by omega)
  intro i li hi
  apply nested Q (a := m+4) (b := n-1) _ _ _ _ i li (by omega)
  · intro j lj hj
    exact ⟨maps j lj (by omega), Nat.le_sub_one_of_lt (bound j (by omega))⟩
  · exact fun j _ hj => inv j (by omega)
  · exact fun a b _ ab lt cmp hb => nf a b ab (by omega) lt.le cmp
  · exact fun a b la ha lb hb => short a b la (by omega) lb (by omega)

end LX

-- Endpoint
namespace LX

/-- An arc of length `m - 2` on the `m` vertices of `[2, m + 1]` leaves a
fixed endpoint. With at most two short witnesses, the rest is a reflection. -/
theorem endpoint (q : ℕ → ℕ) {m : ℕ} (hm : 3 ≤ m)
    (maps : ∀ i, 2 ≤ i → i ≤ m + 1 → 2 ≤ q i ∧ q i ≤ m + 1)
    (inv : ∀ i, 2 ≤ i → i ≤ m + 1 → q (q i) = i)
    (nc : ∀ i j, 2 ≤ i → i < j → j < q i → q i < q j → j ≤ m + 1 → False)
    (long : ∃ i, 2 ≤ i ∧ i ≤ m + 1 ∧ q i = i + (m - 2))
    (few : ((Finset.Icc 2 (m + 1)).filter (fun i => i ≤ q i ∧ q i ≤ i + 1)).card ≤ 2) :
    (q 2 = 2 ∧ ∀ i, 3 ≤ i → i ≤ m + 1 → q i + i = m + 4) ∨
    (q (m + 1) = m + 1 ∧ ∀ i, 2 ≤ i → i ≤ m → q i + i = m + 2) := by
  -- Removing a fixed endpoint leaves a closed interval with at most one witness.
  have rest : ∀ a b e : ℕ, 2 ≤ e → e ≤ m + 1 → q e = e →
      (∀ i, (a ≤ i ∧ i ≤ b) ↔ (2 ≤ i ∧ i ≤ m + 1 ∧ i ≠ e)) →
      ∀ i, a ≤ i → i ≤ b → q i + i = a + b := by
    intro a b e he em fixed interval
    let s := (Finset.Icc 2 (m + 1)).filter (fun i => i ≤ q i ∧ q i ≤ i + 1)
    have mem : e ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he, em⟩, by omega, by omega⟩
    have small : (s.erase e).card ≤ 1 := by
      rw [Finset.card_erase_of_mem mem]
      change s.card ≤ 2 at few
      omega
    have witness : ∀ i, a ≤ i → i ≤ b → i ≤ q i → q i ≤ i + 1 → i ∈ s.erase e := by
      intro i ai ib fi si
      obtain ⟨hi, im, ne⟩ := (interval i).mp ⟨ai, ib⟩
      exact Finset.mem_erase.mpr ⟨ne,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, im⟩, fi, si⟩⟩
    refine nested q (a := a) (b := b) ?_ ?_ ?_ ?_
    · intro i ai ib
      obtain ⟨hi, im, ne⟩ := (interval i).mp ⟨ai, ib⟩
      obtain ⟨lo, up⟩ := maps i hi im
      refine (interval (q i)).mpr ⟨lo, up, ?_⟩
      intro eq
      have back := inv i hi im
      rw [eq, fixed] at back
      exact ne back.symm
    · intro i ai ib
      obtain ⟨hi, im, _⟩ := (interval i).mp ⟨ai, ib⟩
      exact inv i hi im
    · intro i j ai ij jq qq jb
      have hi := (interval i).mp ⟨ai, by omega⟩
      have hj := (interval j).mp ⟨by omega, jb⟩
      exact nc i j hi.1 ij jq qq hj.2.1
    · intro i j ai ib aj jb fi si fj sj
      exact Finset.card_le_one_iff.mp small (witness i ai ib fi si) (witness j aj jb fj sj)
  obtain ⟨l, hl, lm, len⟩ := long
  have bound := (maps l hl lm).2
  have back := inv l hl lm
  have starts : l = 2 ∨ l = 3 := by omega
  rcases starts with rfl | rfl
  · -- The arc (2, m) prevents the last vertex from pairing into its interior.
    have arc : q 2 = m := by omega
    rw [arc] at back
    have fixed : q (m + 1) = m + 1 := by
      have range := maps (m + 1) (by omega) le_rfl
      have rev := inv (m + 1) (by omega) le_rfl
      have lo : q (m + 1) ≠ 2 := by
        intro eq
        rw [eq, arc] at rev
        omega
      have hi : q (m + 1) ≠ m := by
        intro eq
        rw [eq, back] at rev
        omega
      by_contra h
      exact nc 2 (q (m + 1)) le_rfl (by omega) (by omega) (by omega) range.2
    right
    refine ⟨fixed, ?_⟩
    intro i hi im
    have eq := rest 2 m (m + 1) (by omega) le_rfl fixed (by intro x; omega) i hi im
    omega
  · -- The arc (3, m + 1) similarly isolates the first vertex.
    have arc : q 3 = m + 1 := by omega
    rw [arc] at back
    have fixed : q 2 = 2 := by
      have range := maps 2 le_rfl (by omega)
      have rev := inv 2 le_rfl (by omega)
      have lo : q 2 ≠ 3 := by
        intro eq
        rw [eq, arc] at rev
        omega
      have hi : q 2 ≠ m + 1 := by
        intro eq
        rw [eq, back] at rev
        omega
      by_contra h
      exact nc 2 3 le_rfl (by omega) (by omega) (by omega) (by omega)
    left
    refine ⟨fixed, ?_⟩
    intro i hi im
    have eq := rest 3 (m + 1) 2 le_rfl (by omega) fixed (by intro x; omega) i hi im
    omega

end LX

-- LastArc
namespace LX

/-- The tail gaps supply the alternating heights through the window.
They force two occurrences of gap four and at most three short witnesses
over the whole critical table, counting the possible wrap. -/
theorem window_end {n m : ℕ} (p : Equiv.Perm (Fin n)) (hm : 3 ≤ m) (size : n = 2*m+1)
    (reps : ∀ g, 0 < g → g < n → (0 < b p g ↔ ∃ k, 1 ≤ k ∧ k ≤ m-1 ∧ g = 2*k))
    (height : ∀ g, 2 ≤ g → g ≤ m+1 → m ≤ H p g ∧ H p g + b p g = m+1)
    (shape : (H p (m+2) = m-1 ∧ f p (m+2) = 3 ∧ H p (m+1) = m+1) ∨
             (H p (m+2) = m ∧ f p (m+2) = 1 ∧ H p (m+1) = m)) :
    f p 4 = 2 ∧ f p (m+2) + f p (m+1) ≤ 3 := by
  have parity (g : ℕ) (pg : 2 ≤ g) (gw : g ≤ m+1) :
      H p g = m ↔ g = 2*(g/2) := by
    have h := height g pg gw
    have e := reps g (by omega) (by omega)
    constructor
    · intro eq
      obtain ⟨k,_,_,ek⟩ := e.mp (by omega)
      omega
    · intro eq
      have pos := e.mpr ⟨g/2,by omega,by omega,eq⟩
      omega
  have at4 := (parity 4 (by omega) (by omega)).mpr (by decide)
  have at3 := parity 3 (by omega) (by omega)
  have bound3 := height 3 (by omega) (by omega)
  have step4 : H p 4 + f p 4 = H p 3 + 1 := height_step p (by omega) 3
  have stepLast := height_step p (by omega) m
  have bounds := height m (by omega) (by omega)
  have parity1 := parity (m+1) (by omega) le_rfl
  have parity0 := parity m (by omega) (by omega)
  rcases shape with h | h <;> omega

/-- The second occurrence of gap four lies inside the middle interval.
At gap C its arrow has length m−2. -/
theorem long_arc {n m : ℕ} (p : Equiv.Perm (Fin n)) (hm : 3 ≤ m) (size : n = 2*m+1)
    (p0 : tab p 0 0 = 1) (p1 : tab p 0 1 = 0)
    (known : tab p 4 (m+3) = m+3) (many : f p 4 = 2) (few : b p 4 ≤ 1) :
    ∃ i, 2 ≤ i ∧ i ≤ m+1 ∧ tab p (m+2) i = i + (m-2) := by
  obtain ⟨i,hi,hi4,diff⟩ := tab_f_other p 4 (by omega) (m+3)
  have small : i ≤ 4 := by
    by_contra h
    exact diff (tab_b_unique p 4 (by omega) (by omega) few i (m+3) (by omega) hi
      (by omega) (by omega) hi4 known)
  have e := tab_shift p 0 4 i (by omega) hi
  rw [Nat.zero_add, hi4] at e
  have large : 2 ≤ i := by
    by_contra h
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · rw [p0,Nat.mod_eq_of_lt (by omega : 1+4 < n)] at e
      omega
    · rw [p1,Nat.mod_eq_of_lt (by omega : 0+4 < n)] at e
      omega
  refine ⟨i,large,by omega,?_⟩
  have next := tab_shift p 4 (m-2) i (by omega) hi
  rw [show 4+(m-2) = m+2 by omega, hi4, Nat.mod_eq_of_lt (by omega : i + (m-2) < n)] at next
  exact next

end LX

-- Tail
namespace LX

open Finset

variable {n m : ℕ}

/-- Undoing the critical shift joins the two outer pairs and the reflected
interval into one reflected tail of the original row. -/
theorem odd_tail_reflection (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1)
    (c1 : tab p (m+2) (m+2) = 1) (c0 : tab p (m+2) (m+3) = 0)
    (rev : ∀ i, m+4 ≤ i → i < n → tab p (m+2) i + i = (m+4) + (n-1))
    (i : ℕ) (lo : m+2 ≤ i) (hi : i < n) : tab p 0 i + i = n+1 := by
  have sums : tab p (m+2) i + i = m+3 ∨ tab p (m+2) i + i = n+(m+3) := by
    rcases (show i = m+2 ∨ i = m+3 ∨ m+4 ≤ i by omega) with rfl | rfl | h
    · left
      rw [c1]
      omega
    · left
      rw [c0]
      omega
    · right
      rw [rev i h hi]
      omega
  have shift := tab_shift p 0 (m+2) i (by omega) hi
  rw [Nat.zero_add] at shift
  have bound := tab_bounded p 0 i hi
  by_cases small : tab p 0 i + (m+2) < n
  · rw [Nat.mod_eq_of_lt small] at shift
    omega
  · have wrap : n ≤ tab p 0 i + (m+2) := by omega
    have lt : tab p 0 i + (m+2) - n < n := by omega
    rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt lt] at shift
    omega

/-- Position one and the reflected tail exhaust the backward arrows.
Only the tail has positive endpoints, with gap twice the distance from m+1. -/
theorem odd_tail_reps (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1)
    (reflected : ∀ i, m+2 ≤ i → i < n → tab p 0 i + i = n+1)
    (h0 : H p 0 = m) (p1 : tab p 0 1 = 0)
    (g : ℕ) (pg : 0 < g) (gn : g < n) :
    0 < b p g ↔ ∃ k, 1 ≤ k ∧ k ≤ m-1 ∧ g = 2*k := by
  rw [tab_rep p g pg gn]
  constructor
  · rintro ⟨i, gi, hi, fi⟩
    obtain ⟨pos, back, gap⟩ := (tab_rep_iff p g i pg gn hi).mp ⟨gi, fi⟩
    have one : 1 ∉ Ico (m+2) n := fun h => by
      have := (mem_Ico.mp h).1
      omega
    have count : (insert 1 (Ico (m+2) n)).card = H p 0 := by
      rw [card_insert_of_notMem one, Nat.card_Ico, h0]
      omega
    have allBack : ∀ j ∈ insert 1 (Ico (m+2) n), j < n ∧ tab p 0 j < j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · omega
      · obtain ⟨lj, hjn⟩ := mem_Ico.mp h
        have := reflected j lj hjn
        omega
    have mem := tab_backward_mem p 0 _ count allBack i hi back
    have ne : i ≠ 1 := by
      intro eq
      rw [eq, p1] at pos
      omega
    have lo := (mem_Ico.mp ((mem_insert.mp mem).resolve_left ne)).1
    have := reflected i lo hi
    exact ⟨i - (m+1), by omega, by omega, by omega⟩
  · rintro ⟨k, lk, uk, eq⟩
    have hi : m+1+k < n := by omega
    have := reflected (m+1+k) (by omega) hi
    obtain ⟨gi, fi⟩ := (tab_rep_iff p g (m+1+k) pg gn hi).mpr
      ⟨by omega, by omega, by omega⟩
    exact ⟨m+1+k, gi, hi, fi⟩

/-- The known occurrence of gap four is the second position of the tail. -/
theorem odd_tail_four (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1)
    (reflected : ∀ i, m+2 ≤ i → i < n → tab p 0 i + i = n+1) :
    tab p 4 (m+3) = m+3 := by
  have hi : m+3 < n := by omega
  have := reflected (m+3) (by omega) hi
  exact ((tab_rep_iff p 4 (m+3) (by omega) (by omega) hi).mpr
    ⟨by omega, by omega, by omega⟩).2

theorem odd_tail (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1)
    (c1 : tab p (m+2) (m+2) = 1) (c0 : tab p (m+2) (m+3) = 0)
    (rev : ∀ i, m+4 ≤ i → i < n → tab p (m+2) i + i = (m+4) + (n-1))
    (h0 : H p 0 = m) (p1 : tab p 0 1 = 0) :
    (∀ i, m+2 ≤ i → i < n → tab p 0 i + i = n+1) ∧
    (∀ g, 0 < g → g < n → (0 < b p g ↔ ∃ k, 1 ≤ k ∧ k ≤ m-1 ∧ g = 2*k)) ∧
    tab p 4 (m+3) = m+3 := by
  have reflected := odd_tail_reflection p hm size c1 c0 rev
  exact ⟨reflected, odd_tail_reps p hm size reflected h0 p1, odd_tail_four p hm size reflected⟩

end LX

-- Short
namespace LX

open Finset

/-- The reversed suffix uses one occurrence of the two critical gaps.
In degree seven the arrow to zero supplies that occurrence instead. -/
theorem short_count {n : ℕ} (p : Equiv.Perm (Fin n)) {m : ℕ}
    (hm : 3 ≤ m) (size : n = 2 * m + 1)
    (back : tab p (m + 2) (m + 3) = 0)
    (rev : ∀ i, m + 4 ≤ i → i < n → tab p (m + 2) i + i = (m + 4) + (n - 1))
    (total : f p (m + 2) + f p (m + 1) ≤ 3) :
    ((Icc 2 (m + 1)).filter (fun i =>
      i ≤ tab p (m + 2) i ∧ tab p (m + 2) i ≤ i + 1)).card ≤ 2 := by
  let u := (range n).filter (fun i => tab p (m + 2) i = i)
  let v := (range n).filter (fun i => tab p (m + 1) i = i)
  let s := (Icc 2 (m + 1)).filter (fun i =>
    i ≤ tab p (m + 2) i ∧ tab p (m + 2) i ≤ i + 1)
  rw [tab_count p (m + 2), tab_count p (m + 1)] at total
  have bound : (u ∪ v).card ≤ 3 := (card_union_le u v).trans total
  have charge (i : ℕ) (hi : i < n) (lo : i ≤ tab p (m + 2) i)
      (up : tab p (m + 2) i ≤ i + 1) : i ∈ u ∪ v := by
    by_cases fixed : tab p (m + 2) i = i
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr hi, fixed⟩))
    have unit : tab p (m + 2) i = i + 1 := by omega
    have lt := tab_bounded p (m + 2) i hi
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr hi,
      (tab_unit_nowrap_iff p (m + 1) i (by omega) (by omega)).mpr unit⟩))
  have outside : ∃ j, m + 1 < j ∧ j ∈ u ∪ v := by
    by_cases small : m = 3
    · refine ⟨m + 3, by omega, mem_union.mpr (.inr (mem_filter.mpr
        ⟨mem_range.mpr (by omega), ?_⟩))⟩
      apply (tab_unit_iff p (m + 1) (m + 3) (by omega) (by omega)).mpr
      rw [show m + 3 + 1 = n by omega, Nat.mod_self]
      exact back
    · let j := ((m + 4) + (n - 1)) / 2
      have low : m + 4 ≤ j := by omega
      have high : j < n := by omega
      have center := rev j low high
      exact ⟨j, by omega, charge j high (by omega) (by omega)⟩
  obtain ⟨j, hj, hj'⟩ := outside
  have fresh : j ∉ s := by
    intro h
    exact (not_le_of_gt hj) (mem_Icc.mp (mem_filter.mp h).1).2
  have sub : insert j s ⊆ u ∪ v := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hj'
    · obtain ⟨hi, lo, up⟩ := mem_filter.mp hi
      have cap := (mem_Icc.mp hi).2
      exact charge i (by omega) lo up
  have count := (card_le_card sub).trans bound
  rw [card_insert_of_notMem fresh] at count
  change s.card ≤ 2
  omega

end LX

-- Geometry
namespace LX

/-- Complete the odd equality case from the sharp height and gap profile.
The case n=7 is included. -/
theorem odd_geometry {n m : ℕ} (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1)
    (nf : ∀ i j, i < j → j < n → j ≤ tab p (m+2) i → tab p (m+2) i < tab p (m+2) j → False)
    (nb : ∀ i j, i < j → j < n → tab p (m+2) i < tab p (m+2) j → tab p (m+2) j < i → False)
    (floorH : ∀ g, g < n → m ≤ H p g + 1)
    (p0 : tab p 0 0 = 1) (p1 : tab p 0 1 = 0)
    (zero : tab p (m+2) 0 = m+3) (one : tab p (m+2) 1 = m+2)
    (h0 : H p 0 = m) (single : f p 1 = 1) (hlast : H p (n-1) = m-1)
    (mid : ∀ g, 0 < g → g ≤ m+1 → m ≤ H p g ∧ H p g ≤ m+1)
    (pay : ∀ g, 0 < g → g < n →
      m + (if g ≤ m+1 then 1 else 0) = H p g + b p g +
        (if g = n-1 then 1 else 0) + (if g = 1 then 1 else 0)) :
    oddRow m p := by
  have hn : 0 < n := by omega
  have none : f p 0 = 0 := by
    have h := height_wrap p hn
    omega
  have window (g : ℕ) (lo : 2 ≤ g) (hi : g ≤ m+1) : m ≤ H p g ∧ H p g + b p g = m+1 := by
    have h := mid g (by omega) hi
    have e := pay g (by omega) (by omega)
    split_ifs at e <;> omega
  have sat : H p (m+2) + b p (m+2) = m := by
    have e := pay (m+2) (by omega) (by omega)
    split_ifs at e <;> omega
  have few (g : ℕ) (lo : 2 ≤ g) (hi : g < n) : b p g ≤ 1 := by
    by_cases early : g ≤ m+1
    · have h := window g lo early
      omega
    have h := floorH g hi
    have e := pay g (by omega) hi
    split_ifs at e <;> omega
  have low := floorH (m+2) (by omega)
  obtain ⟨cases,inv,c1,c0,rev⟩ := critical_matching p hm size nf nb zero one p1 none
    single (by omega) (by omega) (mid (m+1) (by omega) le_rfl) sat
    (window (m+1) (by omega) le_rfl).2 (few (m+3) (by omega) (by omega))
  obtain ⟨_,reps,known⟩ := odd_tail p hm size c1 c0 rev h0 p1
  obtain ⟨many,tot⟩ := window_end p hm size reps window cases
  have long := long_arc p hm size p0 p1 known many (few 4 (by omega) (by omega))
  have count := short_count p hm size c0 rev tot
  refine ⟨zero,one,c1,c0,rev,endpoint _ hm ?_ ?_ ?_ long count⟩
  · intro i lo hi
    have hi' : i < n := by omega
    have bound := (forward_arc_maps _ (tab_bounded p (m+2)) (tab_inj p (m+2)) nf nb
      (by omega) (by omega) one) i (by omega) (by omega)
    have ne1 : tab p (m+2) i ≠ 1 := fun e => (show i ≠ m+2 by omega)
      (tab_inj p (m+2) i (m+2) hi' (by omega) (e.trans c1.symm))
    have ne2 : tab p (m+2) i ≠ m+2 := fun e => (show i ≠ 1 by omega)
      (tab_inj p (m+2) i 1 hi' (by omega) (e.trans one.symm))
    omega
  · exact fun i _ hi => inv i (by omega)
  · exact fun i j _ ij lt cmp hj => nf i j ij (by omega) lt.le cmp

end LX

-- Inversions
namespace LX

open Finset

variable {n : ℕ}

/-- Total backward displacement. -/
def A (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, (i - q i)

/-- Inversions from a nonbackward position to a backward position. -/
def V_cross (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    if i < j ∧ i ≤ q i ∧ q j < j ∧ q j < q i then 1 else 0

/-- Reindex a sum by a permutation of the initial segment. -/
theorem range_perm_sum (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j) (w : ℕ → ℕ) :
    (∑ i ∈ range n, w (q i)) = ∑ i ∈ range n, w i := by
  have hi : Set.InjOn q (↑(range n) : Set ℕ) :=
    fun i hi j hj => inj i j (mem_range.mp hi) (mem_range.mp hj)
  have he : (range n).image q = range n := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
    intro x hx
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (bounded i (mem_range.mp hi'))
  rw [← sum_image (f := w) hi, he]

/-- At each backward position the number of incoming inversions exceeds
the number of outgoing inversions by its displacement. An inversion out of
a backward position always ends at another backward position, so all such
inversions cancel when the balances are summed. -/
theorem V_cross_eq_A (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j) :
    V_cross q n = A q n := by
  let cross (i j : ℕ) : ℕ :=
    if i < j ∧ i ≤ q i ∧ q j < j ∧ q j < q i then 1 else 0
  let back (i j : ℕ) : ℕ :=
    if i < j ∧ q i < i ∧ q j < j ∧ q j < q i then 1 else 0
  have below (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ range n, if i < k then 1 else 0) = k := by
    have h : (range n).filter (fun i => i < k) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter (s := range n) (fun x => x < k) (fun _ => (1 : ℕ)),
      ← card_eq_sum_ones, h, card_range]
  have balance : ∀ j ∈ range n,
      (∑ i ∈ range n, cross i j) + (∑ i ∈ range n, back i j) =
        (j - q j) + (∑ i ∈ range n, back j i) := by
    intro j hj
    have jn := mem_range.mp hj
    by_cases bj : q j < j
    · -- Count positions left of j and labels below q j in the same sum.
      have count :
          (∑ i ∈ range n, (cross i j + back i j + (if q i < q j then 1 else 0))) =
            ∑ i ∈ range n, ((if i < j then 1 else 0) + back j i) := by
        refine sum_congr rfl ?_
        intro i hi
        by_cases e : i = j
        · subst i
          simp [cross, back]
        have ne : q i ≠ q j := fun h => e (inj i j (mem_range.mp hi) jn h)
        by_cases left : i < j
        · have right : ¬ j < i := by omega
          simp only [cross, back, left, right, bj, true_and, false_and, if_false]
          split_ifs <;> omega
        · have right : j < i := by omega
          simp only [cross, back, left, right, bj, true_and, false_and, if_false]
          split_ifs <;> omega
      have labels : (∑ i ∈ range n, if q i < q j then 1 else 0) = q j :=
        (range_perm_sum q bounded inj (fun x => if x < q j then 1 else 0)).trans
          (below (q j) (bounded j jn).le)
      simp only [sum_add_distrib, labels, below j jn.le] at count
      omega
    · simp [cross, back, bj, Nat.sub_eq_zero_of_le (le_of_not_gt bj)]
  have total := sum_congr (s₁ := range n) rfl balance
  have cancel : (∑ j ∈ range n, ∑ i ∈ range n, back i j) =
      ∑ i ∈ range n, ∑ j ∈ range n, back i j := sum_comm
  rw [sum_add_distrib, sum_add_distrib, cancel] at total
  unfold V_cross A
  rw [sum_comm]
  exact Nat.add_right_cancel total

end LX

-- Reserve
namespace LX

open Finset

variable {n : ℕ}

/-- Number of inversions of the table. -/
def V (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    if i < j ∧ q j < q i then 1 else 0

/-- Crossings of two nonbackward arrows (including contact) or of two
backward arrows (strictly interlaced). -/
def crossings (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    ((if i < j ∧ j ≤ q i ∧ q i < q j then 1 else 0) +
     (if i < j ∧ q i < q j ∧ q j < i then 1 else 0))

/-- For a permutation the reserve is exactly the number of crossings.
The additive formulation retains the bound on inversions in ℕ. -/
theorem reserve_formula (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j) :
    V q n + ((range n).filter (fun i => q i < i)).card + crossings q n = 2 * A q n := by
  let upper (i j : ℕ) : ℕ := if i < j ∧ j ≤ q i ∧ j ≤ q j then 1 else 0
  let lower (i j : ℕ) : ℕ := if i < j ∧ q i < i ∧ q j < i then 1 else 0
  let inside (j k : ℕ) : ℕ := if j < k ∧ q k < j then 1 else 0
  -- Within either class, adding the crossings removes the comparison of labels.
  have pairs : V q n + crossings q n = V_cross q n +
      (∑ i ∈ range n, ∑ j ∈ range n, upper i j) +
      (∑ i ∈ range n, ∑ j ∈ range n, lower i j) := by
    simp only [V, crossings, V_cross, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    refine sum_congr rfl ?_
    intro j hj
    by_cases lt : i < j
    · have ne : q i ≠ q j := fun e =>
        lt.ne (inj i j (mem_range.mp hi) (mem_range.mp hj) e)
      rcases lt_or_gt_of_ne ne with inc | dec
      · have no : ¬ q j < q i := by omega
        simp only [upper, lower, lt, inc, no, true_and, and_true, and_false, if_false]
        split_ifs <;> omega
      · have no : ¬ q i < q j := by omega
        by_cases bi : q i < i
        · have bj : q j < i := by omega
          have ni : ¬ i ≤ q i := by omega
          have nj : ¬ j ≤ q i := by omega
          simp [upper, lower, lt, dec, no, bi, bj, ni, nj]
        have fi : i ≤ q i := by omega
        by_cases bj : q j < j
        · have nj : ¬ j ≤ q j := by omega
          simp [upper, lower, lt, dec, no, bi, fi, bj, nj]
        have fj : j ≤ q j := by omega
        have ij : j ≤ q i := by omega
        simp [upper, lower, lt, dec, no, bi, fi, bj, fj, ij]
    · simp [upper, lower, lt]
  -- At a nonbackward j, the arrows coming from the left and reaching j or
  -- farther are balanced by arrows from the right ending strictly below j.
  have balance : ∀ j ∈ range n,
      (∑ i ∈ range n, upper i j) + (∑ i ∈ range n, lower j i) =
        ∑ i ∈ range n, inside j i := by
    intro j _
    by_cases bj : q j < j
    · have no : ¬ j ≤ q j := by omega
      simp [upper, lower, inside, bj, no]
    have count :
        (∑ i ∈ range n, (upper i j + (if q i < j then 1 else 0))) =
          ∑ i ∈ range n, (inside j i + (if i < j then 1 else 0)) := by
      refine sum_congr rfl ?_
      intro i _
      by_cases e : i = j
      · subst i
        simp [upper, inside, bj]
      simp only [upper, inside]
      split_ifs <;> omega
    have labels : (∑ i ∈ range n, if q i < j then 1 else 0) =
        ∑ i ∈ range n, if i < j then 1 else 0 :=
      range_perm_sum q bounded inj (fun x => if x < j then 1 else 0)
    rw [sum_add_distrib, sum_add_distrib, labels] at count
    simpa [lower, bj] using Nat.add_right_cancel count
  have total := sum_congr (s₁ := range n) rfl balance
  have flipUpper : (∑ j ∈ range n, ∑ i ∈ range n, upper i j) =
      ∑ i ∈ range n, ∑ j ∈ range n, upper i j := sum_comm
  have flipInside : (∑ j ∈ range n, ∑ k ∈ range n, inside j k) =
      ∑ k ∈ range n, ∑ j ∈ range n, inside j k := sum_comm
  rw [sum_add_distrib, flipUpper, flipInside] at total
  -- Each backward interval has one fewer interior point than its length.
  have lengths : (∑ k ∈ range n, ∑ j ∈ range n, inside j k) +
      ((range n).filter (fun i => q i < i)).card = A q n := by
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    unfold A
    refine sum_congr rfl ?_
    intro k hk
    have kn := mem_range.mp hk
    have h : (range n).filter (fun j => j < k ∧ q k < j) = Ico (q k + 1) k := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    simp only [inside]
    rw [← sum_filter (s := range n) (fun j => j < k ∧ q k < j) (fun _ => (1 : ℕ)),
      ← card_eq_sum_ones, h, Nat.card_Ico]
    split_ifs <;> omega
  rw [V_cross_eq_A q bounded inj] at pairs
  omega

end LX

-- Chain
namespace LX

/-- An exceptional chain covers the entire prefix shifted by one, as in (4).
At each cut through the prefix at least one arrow goes across the cut. -/
theorem chain_prefix (r : ℕ → ℕ) {n z : ℕ}
    (zn : z < n) (bounded : ∀ i, i < n → r i < n)
    (inj : ∀ i j, i < n → j < n → r i = r j → i = j)
    (start : 0 < r 0) (fwd : ∀ i, i ≤ z → i ≤ r i)
    (skip : ∀ i j, i ≤ z → i < j → j < r i → r j = j)
    (tail : ∀ j, z < j → j < n → r j ≠ j) :
    z + 1 < n ∧
    (∀ i, i ≤ z → 1 ≤ r i ∧ r i ≤ z + 1) ∧
    (∀ j, 1 ≤ j → j ≤ z + 1 → ∃ i, i ≤ z ∧ r i = j) := by
  have span : ∀ t, t ≤ z → ∃ i, i ≤ t ∧ t < r i := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨0, le_rfl, start⟩
    | succ t ih =>
      intro ht
      obtain ⟨i, hi, hri⟩ := ih (by omega)
      by_cases e : r i = t + 1
      · have ne : r (t + 1) ≠ t + 1 := by
          intro eq
          have he := inj i (t + 1) (by omega) (by omega) (e.trans eq.symm)
          omega
        have hf := fwd (t + 1) ht
        exact ⟨t + 1, le_rfl, by omega⟩
      · exact ⟨i, by omega, by omega⟩
  obtain ⟨a, ha, hra⟩ := span z le_rfl
  have han := bounded a (by omega)
  have last : z + 1 < n := by omega
  refine ⟨last, ?_, ?_⟩
  · intro i hi
    constructor
    · by_cases e : i = 0
      · rw [e]
        omega
      · have hf := fwd i hi
        omega
    · by_contra h
      exact tail (z + 1) (by omega) last (skip i (z + 1) hi (by omega) (by omega))
  · intro j hj cap
    by_cases e : r j = j
    · have hz : j ≤ z := by
        by_contra h
        exact tail j (by omega) (by omega) e
      exact ⟨j, hz, e⟩
    obtain ⟨i, hi, hri⟩ := span (j - 1) (by omega)
    refine ⟨i, by omega, ?_⟩
    by_contra h
    exact e (skip i j (by omega) (by omega) (by omega))

/-- The shift from a smaller gap to a larger one cannot wrap on a label
bounded by one more than the smaller gap. -/
theorem chain_translate (q : ℕ → ℕ → ℕ) {n g b i : ℕ}
    (shift : ∀ u t j, u + t < n → j < n → q (u + t) j = (q u j + t) % n)
    (gb : g ≤ b) (bn : b + 1 < n) (hi : i < n) (cap : q g i ≤ g + 1) :
    q b i = q g i + (b - g) := by
  have e := shift g (b - g) i (by omega) hi
  have lt : q g i + (b - g) < n := by omega
  rw [show g + (b - g) = b by omega, Nat.mod_eq_of_lt lt] at e
  exact e

/-- Two ordered positive gaps cannot both have the exceptional prefix.
The translated smaller prefix already uses the larger gap's last label. -/
theorem exceptional_unique (q : ℕ → ℕ → ℕ) {n v z : ℕ}
    (shift : ∀ g t i, g + t < n → i < n → q (g + t) i = (q g i + t) % n)
    (hv : 0 < v) (vz : v < z) (zn : z + 1 < n)
    (inj : ∀ i j, i < n → j < n → q z i = q z j → i = j)
    (cover : ∀ j, 1 ≤ j → j ≤ v + 1 → ∃ i, i ≤ v ∧ q v i = j)
    (fwd : z ≤ q z z) (cap : q z z ≤ z + 1) : False := by
  obtain ⟨i, hi, e⟩ := cover (q z z - (z - v)) (by omega) (by omega)
  have h := chain_translate q shift (Nat.le_of_lt vz) zn (by omega : i < n) (by omega)
  have he := inj i z (by omega) (by omega) (by omega)
  omega

/-- Consecutive fixed positions of an earlier gap give a forward crossing
or a touch at the critical gap. In particular take i = 0 for a low initial gap. -/
theorem critical_no_fixed_pair (q : ℕ → ℕ → ℕ) {n g C i : ℕ}
    (shift : ∀ u t j, u + t < n → j < n → q (u + t) j = (q u j + t) % n)
    (nc : ∀ a b, a < b → b < n → b ≤ q C a → q C a < q C b → False)
    (gC : g < C) (Cn : C + 1 < n) (ig : i ≤ g)
    (left : q g i = i) (right : q g (i + 1) = i + 1) : False := by
  have hl := chain_translate q shift (Nat.le_of_lt gC) Cn (by omega : i < n) (by omega)
  have hr := chain_translate q shift (Nat.le_of_lt gC) Cn (by omega : i + 1 < n) (by omega)
  exact nc i (i + 1) (by omega) (by omega) (by omega) (by omega)

/-- In the odd case C = m + 2 and n = 2m + 1 with m ≥ 3, hence C + 1 < n.
The absence of forward crossings and touches at C forces the exceptional
chain in the smaller window to jump directly from 0 to 2. -/
theorem chain_critical (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) {n z C k : ℕ}
    (base : ∀ i, i < n → q 0 i = p i) (bounded : ∀ i, i < n → p i < n)
    (shift : ∀ g t i, g + t < n → i < n → q (g + t) i = (q g i + t) % n)
    (nc : ∀ a b, a < b → b < n → b ≤ q C a → q C a < q C b → False)
    (hz : 0 < z) (zC : z < C) (Cn : C + 1 < n)
    (inj : ∀ i j, i < n → j < n → q z i = q z j → i = j)
    (start : q z 0 = k) (hk : 0 < k)
    (fwd : ∀ i, i ≤ z → i ≤ q z i)
    (skip : ∀ i j, i ≤ z → i < j → j < q z i → q z j = j)
    (cap : ∀ i, i ≤ z → q z i ≤ z + 1) :
    k = z + 1 ∧ z = 1 ∧ p 0 = 1 ∧ p 1 = 0 ∧ q C 0 = C + 1 ∧ q C 1 = C := by
  have cap₀ := cap 0 (by omega)
  have zero := chain_translate q shift (Nat.le_of_lt zC) Cn (by omega : 0 < n) cap₀
  have jump : k = z + 1 := by
    by_contra h
    have kz : k ≤ z := by omega
    have ne : q z k ≠ k := by
      intro e
      have he := inj 0 k (by omega) (by omega) (start.trans e.symm)
      omega
    have hf := fwd k kz
    have next := chain_translate q shift (Nat.le_of_lt zC) Cn (by omega : k < n) (cap k kz)
    exact nc 0 k hk (by omega) (by omega) (by omega)
  have fixed : ∀ i, 1 ≤ i → i ≤ z → q z i = i := by
    intro i hi iz
    exact skip 0 i (by omega) (by omega) (by omega)
  have one := fixed 1 le_rfl hz
  have ez : z = 1 := by
    by_contra h
    exact critical_no_fixed_pair q shift nc zC Cn hz one (fixed 2 (by omega) (by omega))
  have atOne := chain_translate q shift (Nat.le_of_lt zC) Cn (by omega : 1 < n) (cap 1 hz)
  have recover : ∀ i, i < n → 0 < q z i → q z i = p i + 1 := by
    intro i hi pos
    have e := shift 0 z i (by omega) hi
    rw [Nat.zero_add, base i hi] at e
    have bound := bounded i hi
    have lt : p i + z < n := by
      by_contra h
      rw [show p i + z = n by omega, Nat.mod_self] at e
      omega
    rw [Nat.mod_eq_of_lt lt] at e
    omega
  have h₀ := recover 0 (by omega) (by omega)
  have h₁ := recover 1 (by omega) (by omega)
  exact ⟨jump, ez, by omega, by omega, by omega, by omega⟩

end LX

-- Cross
namespace LX
open Finset

/-- The summand in (2). A forward crossing includes a touch at j. -/
def crossingWeight (q : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (if i < j ∧ j ≤ q i ∧ q i < q j then 1 else 0) +
  (if i < j ∧ q i < q j ∧ q j < i then 1 else 0)

/-- Group crossings by their second index. -/
theorem crossings_by_second (q : ℕ → ℕ) (n : ℕ) :
    crossings q n = ∑ j ∈ range n, ∑ i ∈ range n, crossingWeight q i j := by
  unfold crossings crossingWeight
  exact sum_comm

theorem crossing_column_pos (q : ℕ → ℕ) {n i j : ℕ} (ij : i < j) (jn : j < n)
    (cross : (j ≤ q i ∧ q i < q j) ∨ (q i < q j ∧ q j < i)) :
    0 < ∑ k ∈ range n, crossingWeight q k j := by
  have pos : 0 < crossingWeight q i j := by
    unfold crossingWeight
    rcases cross with h | h
    · rw [if_pos (And.intro ij h)]
      omega
    · rw [if_pos (And.intro ij h)]
      omega
  exact lt_of_lt_of_le pos (single_le_sum (f := fun k => crossingWeight q k j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (lt_trans ij jn)))

/-- Zero reserve excludes both types of crossing, including forward touches. -/
theorem no_crossings (q : ℕ → ℕ) {n : ℕ} (zero : crossings q n = 0) :
    (∀ i j, i < j → j < n → j ≤ q i → q i < q j → False) ∧
    (∀ i j, i < j → j < n → q i < q j → q j < i → False) := by
  rw [crossings_by_second] at zero
  have none : ∀ j, j < n → ¬ 0 < ∑ i ∈ range n, crossingWeight q i j := by
    intro j jn pos
    have le := single_le_sum (f := fun k => ∑ i ∈ range n, crossingWeight q i k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr jn)
    omega
  exact ⟨fun _ j ij jn h k => none j jn (crossing_column_pos q ij jn (Or.inl ⟨h,k⟩)),
    fun _ j ij jn h k => none j jn (crossing_column_pos q ij jn (Or.inr ⟨h,k⟩))⟩

/-- At each nonfixed j in 1 through z, the preceding chain arrow ends at j
and the next arrow goes forward. Different j give different crossings. -/
theorem chain_crossings (q : ℕ → ℕ) {n z : ℕ}
    (zn : z < n) (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (start : 0 < q 0) (fwd : ∀ i, i ≤ z → i ≤ q i)
    (skip : ∀ i j, i ≤ z → i < j → j < q i → q j = j)
    (tail : ∀ j, z < j → j < n → q j ≠ j) :
    z ≤ crossings q n + ((range n).filter (fun i => q i = i)).card := by
  have cover := (chain_prefix q zn bounded inj start fwd skip tail).2.2
  have pay : ∀ j ∈ range n, (if j ≤ z then 1 else 0) ≤
      (∑ i ∈ range n, crossingWeight q i j) + (if q j = j then 1 else 0) +
        (if j = 0 then 1 else 0) := by
    intro j hj
    by_cases jz : j ≤ z
    · rw [if_pos jz]
      by_cases j0 : j = 0
      · rw [if_pos j0]
        omega
      by_cases fixed : q j = j
      · rw [if_pos fixed]
        omega
      obtain ⟨i, iz, qi⟩ := cover j (by omega) (by omega)
      have ne : i ≠ j := by
        intro eq
        subst i
        exact fixed qi
      have fi := fwd i iz
      have fj := fwd j jz
      have pos := crossing_column_pos q (by omega : i < j) (mem_range.mp hj)
        (Or.inl ⟨by omega, by omega⟩)
      omega
    · rw [if_neg jz]
      exact Nat.zero_le _
  have count : (∑ j ∈ range n, if j ≤ z then (1 : ℕ) else 0) = z + 1 := by
    have eq : (range n).filter (fun j => j ≤ z) = range (z + 1) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, ← card_eq_sum_ones, eq, card_range]
  have total := sum_le_sum pay
  have in0 : 0 ∈ range n := mem_range.mpr (by omega)
  rw [count, sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos in0] at total
  rw [crossings_by_second, card_eq_sum_ones, sum_filter]
  exact Nat.le_of_succ_le_succ total

end LX

-- Deadlines
namespace LX

/-- In odd size the scan starting at a backward position rules out all
heights more than one below the mean. The coarse bound suffices here. -/
theorem odd_floor {n m h D : ℕ} (size : n = 2*m+1)
    (target : D + m = 3*m^2 + 1)
    (coarse : D + h ≤ h*(2*n-h-2) + 2*(n-1)) : m ≤ h+1 := by
  by_contra low
  let k := m-h-2
  have e : m = h+2+k := by unfold k; omega
  have r : 2*n-h-2 = 3*h+8+4*k := by omega
  have s : n-1 = 2*m := by omega
  rw [r,s,e] at coarse
  rw [e] at target
  nlinarith [Nat.zero_le (h*k), Nat.zero_le (k*k)]

/-- The two tight deadlines in the odd case are one turn apart. -/
theorem odd_deadlines {n m h D g s : ℕ} (size : n = 2*m+1)
    (target : D + m = 3*m^2 + 1) (floorH : m ≤ h+1) (gn : g < n) :
    (h < m → g < m+2+s → h*(2*n-h-2)+g < D+s) ∧
    (h < m ∨ h = m ∧ g < m+2+s → h*(2*n-h-2)+g < D+s+n) := by
  have low : h < m → h*(2*n-h-2)+m+2 = D := by
    intro lt
    have e : m = h+1 := by omega
    rw [show 2*n-h-2 = 3*h+4 by omega]
    rw [e] at target ⊢
    nlinarith
  constructor
  · intro lt early
    have eq := low lt
    omega
  · rintro (lt | ⟨eq,early⟩)
    · have e := low lt
      omega
    · subst h
      rw [show 2*n-m-2 = 3*m by omega]
      nlinarith

end LX

-- Exclude
namespace LX

open Finset

/-- If the height rises by one in k steps, at most k − 1 positions are
fixed at the last gap. Equality leaves none at the penultimate gap. -/
theorem height_last_two (H f : ℕ → ℕ) {d z k : ℕ}
    (step : ∀ g, H (g + 1) + f (g + 1) = H g + 1)
    (dist : d + k = z) (pos : 0 < k) (middle : H d + 1 = H z) :
    f z ≤ k - 1 ∧ (2 ≤ k → k - 1 ≤ f z → f (z - 1) = 0) := by
  have rise : ∀ j, d ≤ j → H j + d ≤ H d + j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have h := step j
      omega
  have last := step (z - 1)
  rw [show z - 1 + 1 = z by omega] at last
  have upper := rise (z - 1) (by omega)
  refine ⟨by omega, ?_⟩
  intro two lower
  have prev := step (z - 2)
  rw [show z - 2 + 1 = z - 1 by omega] at prev
  have bound := rise (z - 2) (by omega)
  omega

/-- A low initial gap inside the window excludes an exceptional middle
gap there. The first arrow of the exceptional chain accounts for all
fixed positions, so the next arrow would have to be a unit step. -/
theorem low_initial_excludes_exceptional (q : ℕ → ℕ → ℕ) (H f : ℕ → ℕ)
    {n w d z : ℕ}
    (shift : ∀ g t i, g + t < n → i < n → q (g + t) i = (q g i + t) % n)
    (initial : q d 0 = 0)
    (count : ∀ g, f g = ((range n).filter (fun i => q g i = i)).card)
    (step : ∀ g, H (g + 1) + f (g + 1) = H g + 1)
    (dw : d ≤ w) (zw : z ≤ w) (wn : w < n - 1)
    (middle : H d + 1 = H z) (present : 0 < f z)
    (inj : ∀ i j, i < n → j < n → q z i = q z j → i = j)
    (start : 0 < q z 0) (cap : q z 0 ≤ z + 1)
    (fwd : ∀ i, i ≤ z → i ≤ q z i)
    (skip : ∀ i j, i ≤ z → i < j → j < q z i → q z j = j) : False := by
  -- Translation to a later initial gap could not wrap to zero.
  have dz : d < z := by
    by_contra h
    have e := shift z (d - z) 0 (by omega) (by omega)
    have lt : q z 0 + (d - z) < n := by omega
    rw [show z + (d - z) = d by omega, initial, Nat.mod_eq_of_lt lt] at e
    omega
  let k := z - d
  have dist : d + k = z := by unfold k; omega
  have first : q z 0 = k := by
    have e := shift d k 0 (by omega) (by omega)
    rw [dist, initial, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < n)] at e
    exact e
  obtain ⟨upper, prev⟩ := height_last_two H f step dist (by omega) middle
  -- The positions skipped by the first arrow use the entire allowance.
  have sub : Ico 1 k ⊆ (range n).filter (fun i => q z i = i) := by
    intro i hi
    obtain ⟨lo, lt⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), skip 0 i (by omega) (by omega) (by omega)⟩
  have lower := card_le_card sub
  rw [Nat.card_Ico, ← count z] at lower
  have emptyPrev := prev (by omega) lower
  have fixed := eq_of_subset_of_card_le sub (by rw [Nat.card_Ico, ← count z]; exact upper)
  have unit : q z k = k + 1 := by
    have hf := fwd k (by omega)
    have ne : q z k ≠ k := by
      intro e
      have eq := inj 0 k (by omega) (by omega) (first.trans e.symm)
      omega
    by_contra h
    have hm : k + 1 ∈ (range n).filter (fun i => q z i = i) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), skip k (k + 1) (by omega) (by omega) (by omega)⟩
    rw [← fixed] at hm
    have lt := (mem_Ico.mp hm).2
    omega
  -- A unit step at z is a fixed position at z − 1.
  have bound : q (z - 1) k < n := by
    have e := shift (z - 1) 0 k (by omega) (by omega)
    simp only [Nat.add_zero] at e
    exact e.trans_lt (Nat.mod_lt _ (by omega))
  have e := shift (z - 1) 1 k (by omega) (by omega)
  rw [show z - 1 + 1 = z by omega, unit] at e
  have lt : q (z - 1) k + 1 < n := by
    by_contra h
    rw [show q (z - 1) k + 1 = n by omega, Nat.mod_self] at e
    omega
  rw [Nat.mod_eq_of_lt lt] at e
  have pos : 0 < f (z - 1) := by
    rw [count, card_pos]
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩
  omega

end LX

-- Window
namespace LX
open Finset

/-- Charge a gap for its height deficit and, independently, for lying in
the window. Gap zero pays its own height, which cancels the representative
budget. The only extra charges are at the initial gap d and one hole z. -/
theorem window_accounting {m n w d z : ℕ} (H b : ℕ → ℕ)
    (hw : w < n) (hd : d < n) (hz : z < n)
    (mean : ∑ g ∈ range n, H g = n * m)
    (budget : (∑ g ∈ range n, b g) + (if d = 0 then 0 else 1) = H 0)
    (pay : ∀ g, 0 < g → g < n →
      m + (if g ≤ w then 1 else 0) ≤ H g + b g + (if g = d then 1 else 0) +
        (if g = z then 1 else 0)) :
    w ≤ m + 1 ∧ (w = m + 1 → z ≠ 0 ∧ ∀ g, 0 < g → g < n →
      m + (if g ≤ w then 1 else 0) = H g + b g + (if g = d then 1 else 0) +
        (if g = z then 1 else 0)) := by
  let L : ℕ → ℕ := fun g => m + (if g ≤ w then 1 else 0) + (if g = 0 then H 0 else 0)
  let R : ℕ → ℕ := fun g => H g + b g +
    (if g = d then (if d = 0 then 0 else 1) else 0) + (if g = z then 1 else 0) +
    (if g = 0 then m + 1 else 0)
  have in0 : 0 ∈ range n := mem_range.mpr (by omega)
  have ind : d ∈ range n := mem_range.mpr hd
  have inz : z ∈ range n := mem_range.mpr hz
  have count : (∑ g ∈ range n, if g ≤ w then (1 : ℕ) else 0) = w + 1 := by
    have f : (range n).filter (fun g => g ≤ w) = range (w + 1) := by
      ext g
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, f]
    simp
  have sl : (∑ g ∈ range n, L g) = n * m + (w + 1) + H 0 := by
    simp only [L, sum_add_distrib, count, sum_const, card_range, nsmul_eq_mul, Nat.cast_id,
      sum_ite_eq', if_pos in0]
  have sr : (∑ g ∈ range n, R g) = n * m + H 0 + 1 + (m + 1) := by
    simp only [R, sum_add_distrib, mean, sum_ite_eq', if_pos in0, if_pos ind, if_pos inz]
    omega
  have lef : ∀ g ∈ range n, L g ≤ R g := by
    intro g hg
    by_cases h : g = 0
    · subst g
      simp only [L, R, Nat.zero_le, ↓reduceIte]
      omega
    have p := pay g (by omega) (mem_range.mp hg)
    by_cases hgd : g = d
    · have dn : d ≠ 0 := by omega
      simpa only [L, R, if_neg h, if_neg dn, Nat.add_zero] using p
    · simpa only [L, R, if_neg h, if_neg hgd, Nat.add_zero] using p
  have le := sum_le_sum lef
  refine ⟨by omega, fun eq => ?_⟩
  have exactPay : ∀ g ∈ range n, L g = R g := by
    intro g hg
    by_contra ne
    have strict := sum_lt_sum lef ⟨g, hg, (lef g hg).lt_of_ne ne⟩
    omega
  constructor
  · intro z0
    subst z
    have e := exactPay 0 in0
    simp only [L, R, Nat.zero_le, ↓reduceIte] at e
    omega
  intro g pos gn
  have h : g ≠ 0 := by omega
  have e := exactPay g (mem_range.mpr gn)
  by_cases hgd : g = d
  · have dn : d ≠ 0 := by omega
    simpa only [L, R, if_neg h, if_neg dn, Nat.add_zero] using e
  · simpa only [L, R, if_neg h, if_neg hgd, Nat.add_zero] using e

/-- If a positive noninitial middle gap is unpaid, it must be the
unique hole. A low initial gap in the window already pays one charge
through its forced representative at position d+1. -/
theorem count_window {m n w d : ℕ} (H b : ℕ → ℕ)
    (hw : w < n) (hd : d < n)
    (mean : ∑ g ∈ range n, H g = n * m)
    (budget : (∑ g ∈ range n, b g) + (if d = 0 then 0 else 1) = H 0)
    (floorH : ∀ g, g < n → m ≤ H g + 1)
    (low : ∀ g, g < n → H g < m → g ≠ d → 0 < b g)
    (early : ∀ g, g ≤ w → H g < m → g = d)
    (forced : 0 < d → d ≤ w → H d < m → 0 < b d)
    (unique : ∀ i j, 0 < i → i ≤ w → H i = m → i ≠ d → b i = 0 →
      0 < j → j ≤ w → H j = m → j ≠ d → b j = 0 → i = j) :
    w ≤ m + 1 ∧ (w = m + 1 →
      ∃ z, 0 < z ∧ z ≤ w ∧ H z = m ∧ z ≠ d ∧ b z = 0 ∧
      ∀ g, 0 < g → g < n →
        m + (if g ≤ w then 1 else 0) = H g + b g + (if g = d then 1 else 0) +
          (if g = z then 1 else 0)) := by
  let hole (g : ℕ) := 0 < g ∧ g ≤ w ∧ H g = m ∧ g ≠ d ∧ b g = 0
  have choice : ∃ z, z < n ∧ (z ≠ 0 → hole z) ∧ ∀ g, hole g → g = z := by
    by_cases ex : ∃ g, hole g
    · obtain ⟨z, hz⟩ := ex
      obtain ⟨a, c, e, nd, hb⟩ := hz
      refine ⟨z, by omega, fun _ => ⟨a,c,e,nd,hb⟩, ?_⟩
      rintro g ⟨ag,cg,eg,ndg,hbg⟩
      exact unique g z ag cg eg ndg hbg a c e nd hb
    · exact ⟨0, by omega, fun h => (h rfl).elim, fun g hg => (ex ⟨g,hg⟩).elim⟩
  obtain ⟨z, hz, spec, allz⟩ := choice
  have pay : ∀ g, 0 < g → g < n →
      m + (if g ≤ w then 1 else 0) ≤ H g + b g + (if g = d then 1 else 0) +
        (if g = z then 1 else 0) := by
    intro g pg gn
    have floor := floorH g gn
    by_cases lo : H g < m
    · by_cases inside : g ≤ w
      · have eg := early g inside lo
        subst g
        have bpos := forced pg inside lo
        split_ifs <;> omega
      · by_cases same : g = d
        · split_ifs <;> omega
        have bpos := low g gn lo same
        split_ifs <;> omega
    by_contra lack
    have missing : hole g := by
      unfold hole
      split_ifs at lack <;> omega
    have eg := allz g missing
    split_ifs at lack <;> omega
  obtain ⟨bound,sat⟩ := window_accounting H b hw hd hz mean budget pay
  refine ⟨bound, fun eq => ?_⟩
  obtain ⟨nz,all⟩ := sat eq
  obtain ⟨a,c,e,nd,hb⟩ := spec nz
  exact ⟨z,a,c,e,nd,hb,all⟩

end LX

-- OddCore
namespace LX
open Finset

/-- The odd scan bounds force the critical table and all the multiplicity
constraints (7)–(8). The source of the inequalities is kept explicit:
low prefix deadline, near-deadline chain, and reserve from crossings. -/
theorem odd_profile {n m d : ℕ} (q : ℕ → ℕ → ℕ) (H f b S : ℕ → ℕ)
    (hm : 3 ≤ m) (size : n = 2*m+1) (hd : d < n)
    (initial : q d 0 = 0) (first : ∀ g, g < n → q g 0 = 0 → g = d)
    (bounded : ∀ g i, i < n → q g i < n)
    (inj : ∀ g i j, i < n → j < n → q g i = q g j → i = j)
    (shift : ∀ g t i, g + t < n → i < n → q (g + t) i = (q g i + t) % n)
    (count : ∀ g, f g = ((range n).filter (fun i => q g i = i)).card)
    (step : ∀ g, H (g + 1) + f (g + 1) = H g + 1)
    (mean : ∑ g ∈ range n, H g = n * m)
    (budget : (∑ g ∈ range n, b g) + (if d = 0 then 0 else 1) = H 0)
    (rep : ∀ g, 0 < g → g < n → (0 < b g ↔ ∃ i, g < i ∧ i < n ∧ q g i = i))
    (floorH : ∀ g, g < n → m ≤ H g + 1)
    (deadline : ∀ g, g < n → H g < m → g < m + 2 + S g →
      ∀ i, i < n → i ≤ g + 1 → q g i = i)
    (exceptional : ∀ g, 0 < g → g < n → g ≠ d → 0 < f g → b g = 0 →
      (H g < m ∨ H g = m ∧ g < m + 2 + S g) →
      (∀ i, i ≤ g → i ≤ q g i) ∧
      (∀ i j, i ≤ g → i < j → j < q g i → q g j = j) ∧
      g ≤ S g + f g)
    (few : ∀ g, g < n → g ≠ d → f g + H g < n)
    (cross : ∀ g, g < n → S g = 0 → ∀ a b, a < b → b < n →
      b ≤ q g a → q g a < q g b → False) :
    S (m+2) = 0 ∧ H (m+2) ≤ m ∧
    q 0 0 = 1 ∧ q 0 1 = 0 ∧ q (m+2) 0 = m+3 ∧ q (m+2) 1 = m+2 ∧
    d = n-1 ∧ H 0 = m ∧ H 1 = m ∧ f 1 = 1 ∧ H d = m-1 ∧
    (∀ g, 0 < g → g ≤ m+1 → m ≤ H g ∧ H g ≤ m+1) ∧
    (∀ g, m+2 ≤ g → g < n → H g ≤ m) ∧
    (∀ g, 0 < g → g < n →
      m + (if g ≤ m+1 then 1 else 0) = H g + b g +
        (if g = d then 1 else 0) + (if g = 1 then 1 else 0)) := by
  have start : ∀ g, g < n → g ≠ d → 0 < q g 0 := by
    intro g gn ne
    exact Nat.pos_of_ne_zero (fun e => ne (first g gn e))
  have tail : ∀ g, 0 < g → g < n → b g = 0 → ∀ j, g < j → j < n → q g j ≠ j := by
    intro g pg gn no j gj jn eq
    have bp := (rep g pg gn).mpr ⟨j, gj, jn, eq⟩
    omega
  -- Outside the windows, a low gap can miss a representative only if initial.
  have low : ∀ g, g < n → H g < m → g ≠ d → 0 < b g := by
    intro g gn lo ne
    have late : m + 2 + S g ≤ g := by
      by_contra h
      exact ne (first g gn (deadline g gn lo (by omega) 0 (by omega) (by omega)))
    have pg : 0 < g := by omega
    have prev := step (g-1)
    rw [show g-1+1=g by omega] at prev
    have lb := floorH (g-1) (by omega)
    have ub := few g gn ne
    by_contra no
    have cost := (exceptional g pg gn ne (by omega) (by omega) (Or.inl lo)).2.2
    have hg := floorH g gn
    omega
  -- Each allowed window satisfies the sharp counting bound.
  have window : ∀ w, w ≤ m+2 → (∀ g, g ≤ w → H g ≤ m → g < m+2+S g) →
      w ≤ m+1 ∧ (w = m+1 →
        ∃ z, 0 < z ∧ z ≤ w ∧ H z = m ∧ z ≠ d ∧ b z = 0 ∧
        ∀ g, 0 < g → g < n →
          m + (if g ≤ w then 1 else 0) = H g + b g + (if g = d then 1 else 0) +
            (if g = z then 1 else 0)) := by
    intro w cw allow
    have early : ∀ g, g ≤ w → H g < m → g = d := by
      intro g gw lo
      exact first g (by omega)
        (deadline g (by omega) lo (allow g gw (by omega)) 0 (by omega) (by omega))
    have forced : 0 < d → d ≤ w → H d < m → 0 < b d := by
      intro pd dw lo
      exact (rep d pd hd).mpr ⟨d+1, by omega, by omega,
        deadline d hd lo (allow d dw (by omega)) (d+1) (by omega) le_rfl⟩
    apply count_window H b (by omega) hd mean budget floorH low early forced
    have absent : ∀ g, 0 < g → g ≤ w → H g = m → f g = 0 → g = d+1 ∧ H d < m := by
      intro g pg gw mid missing
      have prev := step (g-1)
      rw [show g-1+1=g by omega] at prev
      have e := early (g-1) (by omega) (by omega)
      rw [e] at prev
      omega
    have conflict : ∀ z, 0 < z → z ≤ w → H z = m → z ≠ d → b z = 0 →
        0 < f z → d ≤ w → H d < m → False := by
      intro z pz zw mid ne no pres dw lo
      have zn : z < n := by omega
      have st := start z zn ne
      obtain ⟨fw,sk,_⟩ := exceptional z pz zn ne pres no (Or.inr ⟨mid,allow z zw (by omega)⟩)
      have cap := (chain_prefix _ zn (bounded z) (inj z) st fw sk (tail z pz zn no)).2.1 0 (by omega)
      have lb := floorH d hd
      exact low_initial_excludes_exceptional q H f shift initial count step dw zw (by omega)
        (by omega) pres (inj z) st cap.2 fw sk
    have ordered : ∀ v z, 0 < v → v ≤ w → H v = m → v ≠ d → b v = 0 →
        0 < z → z ≤ w → H z = m → z ≠ d → b z = 0 → v < z → False := by
      intro v z pv vw mv nv bv pz zw mz nz bz vz
      by_cases av : f v = 0
      · obtain ⟨ev,lo⟩ := absent v pv vw mv av
        by_cases az : f z = 0
        · have ez := (absent z pz zw mz az).1
          omega
        exact conflict z pz zw mz nz bz (by omega) (by omega) lo
      by_cases az : f z = 0
      · obtain ⟨ez,lo⟩ := absent z pz zw mz az
        exact conflict v pv vw mv nv bv (by omega) (by omega) lo
      have vn : v < n := by omega
      have zn : z < n := by omega
      obtain ⟨fv,sv,_⟩ := exceptional v pv vn nv (by omega) bv (Or.inr ⟨mv,allow v vw (by omega)⟩)
      obtain ⟨fz,sz,_⟩ := exceptional z pz zn nz (by omega) bz (Or.inr ⟨mz,allow z zw (by omega)⟩)
      have cov := (chain_prefix _ vn (bounded v) (inj v) (start v vn nv) fv sv (tail v pv vn bv)).2.2
      have cap := (chain_prefix _ zn (bounded z) (inj z) (start z zn nz) fz sz (tail z pz zn bz)).2.1 z le_rfl
      exact exceptional_unique q shift pv vz (by omega) (inj z) cov (fz z le_rfl) cap.2
    intro i j pi iw mi ni bi pj jw mj nj bj
    have h1 := ordered i j pi iw mi ni bi pj jw mj nj bj
    have h2 := ordered j i pj jw mj nj bj pi iw mi ni bi
    exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
  -- The longer window would be impossible. At the critical gap the
  -- reserve must vanish, and so a low prefix can no longer occur.
  have crit : S (m+2) = 0 ∧ H (m+2) ≤ m := by
    by_contra h
    have bound := (window (m+2) le_rfl (by
      intro g gw hg
      by_cases e : g = m+2
      · subst g
        omega
      omega)).1
    omega
  have nc := cross (m+2) (by omega) crit.1
  have high : ∀ g, g ≤ m+1 → m ≤ H g := by
    intro g gw
    by_contra lo
    have fix := deadline g (by omega) (by omega) (by omega)
    exact critical_no_fixed_pair q shift nc (by omega : g < m+2) (by omega)
      (Nat.zero_le g) (fix 0 (by omega) (by omega)) (fix 1 (by omega) (by omega))
  obtain ⟨z,pz,zw,mz,nz,bz,pay⟩ :=
    (window (m+1) (by omega) (by intro g gw _; omega)).2 rfl
  have zn : z < n := by omega
  have pres : 0 < f z := by
    have prev := step (z-1)
    rw [show z-1+1=z by omega] at prev
    have bound := high (z-1) (by omega)
    omega
  obtain ⟨fw,sk,_⟩ := exceptional z pz zn nz pres bz (Or.inr ⟨mz,by omega⟩)
  have st := start z zn nz
  have cap := (chain_prefix _ zn (bounded z) (inj z) st fw sk (tail z pz zn bz)).2.1
  obtain ⟨_,ez,p0,p1,c0,c1⟩ := chain_critical (q 0) q (fun _ _ => rfl) (bounded 0)
    shift nc pz (by omega) (by omega) (inj z) rfl st fw sk (fun i hi => (cap i hi).2)
  subst z
  have ed : d = n-1 := by
    have e := shift 0 d 0 (by omega) (by omega)
    rw [Nat.zero_add, initial, p0] at e
    by_contra h
    rw [Nat.mod_eq_of_lt (by omega : 1+d < n)] at e
    omega
  have count1 : f 1 = 1 := by
    have ee : (range n).filter (fun i => q 1 i = i) = {1} := by
      ext i
      rw [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi,fix⟩
        have pos := (cap 0 (by omega)).1
        by_cases e : i = 0
        · subst i
          omega
        have t := tail 1 (by omega) zn bz i
        omega
      · rintro rfl
        have e := shift 0 1 1 (by omega) (by omega)
        rw [Nat.zero_add, p1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at e
        exact ⟨by omega,e⟩
    rw [count, ee, card_singleton]
  have zer := step 0
  rw [Nat.zero_add] at zer
  have endH : H d = m-1 := by
    have e := pay d (by omega) hd
    have lb := floorH d hd
    split_ifs at e <;> omega
  refine ⟨crit.1,crit.2,p0,p1,c0,c1,ed,by omega,mz,count1,endH,?_,?_,pay⟩
  · intro g pg gw
    have e := pay g pg (by omega)
    have lb := high g gw
    split_ifs at e <;> omega
  · intro g gc gn
    have e := pay g (by omega) gn
    split_ifs at e <;> omega

end LX

-- OddScan
namespace LX
open Finset

/-- Apply the counting theorem to a genuine permutation. The hypotheses
are the numerical coarse scan bound and the two scan tests of [U]. -/
theorem odd_scan_profile {n m D : ℕ} (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1) (target : D + m = 3*m^2 + 1)
    (coarse : ∀ g, g < n → D + H p g ≤ H p g * (2*n-H p g-2) + 2*(n-1))
    (estimate1 : ∀ g i, g < n → i < n → i ≤ g+1 → tab p g i ≠ i →
      D + 2*A (tab p g) n ≤ H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g)
    (estimate2 : ∀ g, 0 < g → g < n → 2 ≤ H p g → 0 < f p g → tab p g 0 ≠ 0 →
      (∀ j, g < j → j < n → tab p g j ≠ j) →
      H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g < D + 2*A (tab p g) n + n →
      (∀ i, i ≤ g → i ≤ tab p g i) ∧
      (∀ i j, i ≤ g → i < j → j < tab p g i → tab p g j = j)) :
    crossings (tab p (m+2)) n = 0 ∧ H p (m+2) ≤ m ∧
    tab p 0 0 = 1 ∧ tab p 0 1 = 0 ∧ tab p (m+2) 0 = m+3 ∧ tab p (m+2) 1 = m+2 ∧
    H p 0 = m ∧ H p 1 = m ∧ f p 1 = 1 ∧ H p (n-1) = m-1 ∧
    (∀ g, 0 < g → g ≤ m+1 → m ≤ H p g ∧ H p g ≤ m+1) ∧
    (∀ g, m+2 ≤ g → g < n → H p g ≤ m) ∧
    (∀ g, 0 < g → g < n →
      m + (if g ≤ m+1 then 1 else 0) = H p g + b p g +
        (if g = n-1 then 1 else 0) + (if g = 1 then 1 else 0)) := by
  have hn : 0 < n := by omega
  obtain ⟨d,hd,init,first⟩ := tab_initial p hn
  let S := fun g => crossings (tab p g) n
  have reserve (g : ℕ) : V (tab p g) n + H p g + S g = 2*A (tab p g) n := by
    rw [tab_height]
    exact reserve_formula _ (tab_bounded p g) (tab_inj p g)
  have floorH (g : ℕ) (gn : g < n) : m ≤ H p g + 1 :=
    odd_floor size target (coarse g gn)
  have prefixBound (g : ℕ) (gn : g < n) (low : H p g < m) (early : g < m+2+S g)
      (i : ℕ) (hi : i < n) (ig : i ≤ g+1) : tab p g i = i := by
    by_contra ne
    have scan := estimate1 g i gn hi ig ne
    have eq := reserve g
    have small := (odd_deadlines (s := S g) size target (floorH g gn) gn).1 low early
    omega
  have cases (g : ℕ) (pg : 0 < g) (gn : g < n) (ne : g ≠ d)
      (pres : 0 < f p g) (empty : b p g = 0)
      (early : H p g < m ∨ H p g = m ∧ g < m + 2 + S g) :
      (∀ i, i ≤ g → i ≤ tab p g i) ∧
      (∀ i j, i ≤ g → i < j → j < tab p g i → tab p g j = j) ∧
      g ≤ S g + f p g := by
    have tail : ∀ j, g < j → j < n → tab p g j ≠ j := by
      intro j gj jn fix
      have pos := (tab_rep p g pg gn).mpr ⟨j,gj,jn,fix⟩
      omega
    have start : tab p g 0 ≠ 0 := fun e => ne (first g gn e)
    have eq := reserve g
    have lb := floorH g gn
    have small := (odd_deadlines (s := S g) size target lb gn).2 early
    obtain ⟨fwd,skip⟩ := estimate2 g pg gn (by omega) pres start tail (by omega)
    refine ⟨fwd,skip,?_⟩
    rw [tab_count]
    exact chain_crossings _ gn (tab_bounded p g) (tab_inj p g) (Nat.pos_of_ne_zero start)
      fwd skip tail
  have profile := odd_profile (tab p) (H p) (f p) (b p) S hm size hd init first
    (tab_bounded p) (tab_inj p) (tab_shift p) (tab_count p) (height_step p hn)
    (tab_mean p size) (tab_budget p hd init) (tab_rep p) floorH prefixBound cases
    (tab_few p hd init) (fun _ _ h => (no_crossings _ h).1)
  obtain ⟨s,cap,left,right,c0,c1,ed,profile'⟩ := profile
  subst d
  exact ⟨s,cap,left,right,c0,c1,profile'⟩

end LX

-- Odd
namespace LX

/-- Equality classification for an odd-sized sorting row under the coarse
and two refined scan estimates. -/
theorem odd_classify {n m D : ℕ} (p : Equiv.Perm (Fin n))
    (hm : 3 ≤ m) (size : n = 2*m+1) (target : D + m = 3*m^2 + 1)
    (coarse : ∀ g, g < n → D + H p g ≤ H p g * (2*n-H p g-2) + 2*(n-1))
    (estimate1 : ∀ g i, g < n → i < n → i ≤ g+1 → tab p g i ≠ i →
      D + 2*A (tab p g) n ≤ H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g)
    (estimate2 : ∀ g, 0 < g → g < n → 2 ≤ H p g → 0 < f p g → tab p g 0 ≠ 0 →
      (∀ j, g < j → j < n → tab p g j ≠ j) →
      H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g < D + 2*A (tab p g) n + n →
      (∀ i, i ≤ g → i ≤ tab p g i) ∧
      (∀ i j, i ≤ g → i < j → j < tab p g i → tab p g j = j)) :
    oddRow m p := by
  obtain ⟨zero,_,p0,p1,c0,c1,h0,_,f1,hl,mid,_,sat⟩ :=
    odd_scan_profile p hm size target coarse estimate1 estimate2
  obtain ⟨nf,nb⟩ := no_crossings _ zero
  exact odd_geometry p hm size nf nb (fun g gn => odd_floor size target (coarse g gn))
    p0 p1 c0 c1 h0 f1 hl mid sat

/-- For n odd and at least seven, the directed LX diameter lower bound
and scan estimates imply the exact two-point count of A186144. -/
theorem odd_of_scans {n m D : ℕ}
    (hm : 3 ≤ m) (size : n = 2*m+1) (target : D + m = 3*m^2 + 1)
    (lower : D ≤ OMA.S_oeis_a186144.diam n)
    (coarse : ∀ p : Equiv.Perm (Fin n),
      D ≤ OMA.S_oeis_a186144.dist n p⁻¹ → ∀ g, g < n → D + H p g ≤ H p g * (2*n-H p g-2) + 2*(n-1))
    (estimate1 : ∀ p : Equiv.Perm (Fin n),
      D ≤ OMA.S_oeis_a186144.dist n p⁻¹ → ∀ g i, g < n → i < n → i ≤ g+1 → tab p g i ≠ i →
      D + 2*A (tab p g) n ≤ H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g)
    (estimate2 : ∀ p : Equiv.Perm (Fin n),
      D ≤ OMA.S_oeis_a186144.dist n p⁻¹ → ∀ g, 0 < g → g < n → 2 ≤ H p g → 0 < f p g → tab p g 0 ≠ 0 →
      (∀ j, g < j → j < n → tab p g j ≠ j) →
      H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g < D + 2*A (tab p g) n + n →
      (∀ i, i ≤ g → i ≤ tab p g i) ∧
      (∀ i j, i ≤ g → i < j → j < tab p g i → tab p g j = j)) :
    OMA.S_oeis_a186144.a n = 2 := by
  apply odd_of_classification hm size lower
  intro p hp
  exact odd_classify p hm size target (coarse p hp) (estimate1 p hp) (estimate2 p hp)

end LX

-- PrefixCost
namespace LX
open Finset

theorem shifted_interval_count (a : ℕ) {b n : ℕ} (bn : b < n) :
    (∑ j ∈ range n, if a ≤ j ∧ j ≤ b then (1 : ℕ) else 0) = b + 1 - a := by
  have eq : (range n).filter (fun j => a ≤ j ∧ j ≤ b) = Ico a (b + 1) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, ← card_eq_sum_ones, eq, Nat.card_Ico]

/-- Two distinct earlier arrows reaching j and j+1 both cross the arrow at j. -/
theorem shifted_column_two (r : ℕ → ℕ) {n a b j : ℕ}
    (aj : a < j) (bj : b < j) (jn : j < n)
    (ra : r a = j) (rb : r b = j + 1) (rj : j + 1 < r j) :
    2 ≤ ∑ i ∈ range n, crossingWeight r i j := by
  have ne : b ≠ a := by
    intro e
    subst b
    omega
  have hit : ∀ i, i < j → j ≤ r i → r i < r j → 1 ≤ crossingWeight r i j := by
    intro i ij lo hi
    unfold crossingWeight
    rw [if_pos (And.intro ij (And.intro lo hi))]
    omega
  have ha := hit a aj (by omega) (by omega)
  have hb := hit b bj (by omega) (by omega)
  have mem : b ∈ (range n).erase a :=
    mem_erase.mpr ⟨ne, mem_range.mpr (lt_trans bj jn)⟩
  have le := single_le_sum (f := fun i => crossingWeight r i j)
    (fun _ _ => Nat.zero_le _) mem
  rw [← sum_erase_add (range n) (fun i => crossingWeight r i j)
    (mem_range.mpr (lt_trans aj jn))]
  omega

/-- After shifting the chain, every column from 2 to g has a touch.
Every nonfixed column from 1 to g also has an arrow reaching one place farther. -/
theorem shifted_chain_cost (q r : ℕ → ℕ) {n g : ℕ}
    (hg : 0 < g) (gn : g + 2 < n)
    (shift : ∀ i, i ≤ g → r i = q i + 1)
    (fwd : ∀ i, i ≤ g → i ≤ q i)
    (cover : ∀ j, 1 ≤ j → j ≤ g + 1 → ∃ i, i ≤ g ∧ q i = j)
    (_tail : ∀ j, g < j → j < n → q j ≠ j) :
    (g - 1) + g ≤ crossings r n + ((range n).filter (fun i => q i = i)).card := by
  have pay : ∀ j ∈ range n,
      (if 2 ≤ j ∧ j ≤ g then 1 else 0) + (if 1 ≤ j ∧ j ≤ g then 1 else 0) ≤
      (∑ i ∈ range n, crossingWeight r i j) + (if q j = j then 1 else 0) := by
    intro j hj
    have jn := mem_range.mp hj
    by_cases hjg : 1 ≤ j ∧ j ≤ g
    · rw [if_pos hjg]
      have fj := fwd j hjg.2
      have sj := shift j hjg.2
      have touch : 2 ≤ j → ∃ a, a < j ∧ r a = j := by
        intro two
        obtain ⟨a, ag, qa⟩ := cover (j - 1) (by omega) (by omega)
        have fa := fwd a ag
        have sa := shift a ag
        exact ⟨a, by omega, by omega⟩
      by_cases fixed : q j = j
      · rw [if_pos fixed]
        by_cases two : 2 ≤ j ∧ j ≤ g
        · rw [if_pos two]
          obtain ⟨a, aj, ra⟩ := touch two.1
          have pos := crossing_column_pos r aj jn (Or.inl ⟨by omega, by omega⟩)
          omega
        rw [if_neg two]
        omega
      rw [if_neg fixed]
      obtain ⟨b, bg, qb⟩ := cover j hjg.1 (by omega)
      have fb := fwd b bg
      have sb := shift b bg
      have ne : b ≠ j := by
        intro e
        subst b
        exact fixed qb
      have bj : b < j := by omega
      by_cases two : 2 ≤ j ∧ j ≤ g
      · rw [if_pos two]
        obtain ⟨a, aj, ra⟩ := touch two.1
        have both := shifted_column_two r aj bj jn ra (by omega) (by omega)
        omega
      rw [if_neg two]
      have pos := crossing_column_pos r bj jn (Or.inl ⟨by omega, by omega⟩)
      omega
    · rw [if_neg hjg, if_neg (show ¬ (2 ≤ j ∧ j ≤ g) by omega)]
      exact Nat.zero_le _
  have bound : g < n := by omega
  have total := sum_le_sum pay
  rw [sum_add_distrib, shifted_interval_count 2 bound, shifted_interval_count 1 bound,
    sum_add_distrib] at total
  rw [crossings_by_second, card_eq_sum_ones, sum_filter]
  omega

/-- A shifted fixed prefix contributes all k adjacent touches. -/
theorem shifted_fixed_cost (r : ℕ → ℕ) {n k : ℕ}
    (hk : 0 < k) (kn : k < n) (shift : ∀ i, i ≤ k → r i = i + 1) :
    k ≤ crossings r n := by
  have pay : ∀ j ∈ range n, (if 1 ≤ j ∧ j ≤ k then 1 else 0) ≤
      ∑ i ∈ range n, crossingWeight r i j := by
    intro j hj
    by_cases h : 1 ≤ j ∧ j ≤ k
    · rw [if_pos h]
      have prev := shift (j - 1) (by omega)
      have curr := shift j h.2
      exact crossing_column_pos r (by omega : j - 1 < j) (mem_range.mp hj)
        (Or.inl ⟨by omega, by omega⟩)
    rw [if_neg h]
    exact Nat.zero_le _
  have total := sum_le_sum pay
  rw [shifted_interval_count 1 kn] at total
  rw [crossings_by_second]
  omega

end LX

-- ReserveStep
namespace LX

open Finset

variable {n : ℕ}

/-- Each inversion lost at the wrapped label is paid for by the indicator
on the left. The extra term for k ≤ i cancels that indicator outside i < k. -/
theorem reserve_step_pair {i k a b u v : ℕ} (hu : u < n) (hv : v < n)
    (ha : u = a + 1 ∨ (a + 1 = n ∧ u = 0))
    (hb : v = b + 1 ∨ (b + 1 = n ∧ v = 0)) :
    (if i < k ∧ v < u then 1 else 0) + (if u < 1 then 1 else 0) =
      (if i < k ∧ b < a then 1 else 0) + (if u < 1 ∧ k < i + 1 then 1 else 0) +
        (if v < 1 ∧ i < k then 1 else 0) := by
  by_cases h : i < k
  · have no : ¬ k < i + 1 := by omega
    simp only [h, no, true_and, and_true, and_false, if_false, add_zero]
    split_ifs <;> omega
  · have yes : k < i + 1 := by omega
    simp only [h, yes, false_and, and_false, and_true, if_false, zero_add, add_zero]

/-- A unit shift of the labels changes the reserve by the size of the
table minus one and the two consecutive heights. -/
theorem reserve_step (p : Equiv.Perm (Fin n)) (hn : 0 < n) (g : ℕ) :
    crossings (tab p (g + 1)) n + 1 + H p g + H p (g + 1) =
      crossings (tab p g) n + n := by
  let x := tab p g
  let y := tab p (g + 1)
  have step (i : ℕ) (hi : i < n) :
      y i = x i + 1 ∨ (x i + 1 = n ∧ y i = 0) := by
    unfold x y
    rw [tab_eq p g hi, tab_eq p (g + 1) hi]
    exact q_step p hn g ⟨i, hi⟩
  -- The unique wrapped label contributes its position to the displacement.
  let wrap (i : ℕ) : ℕ := if y i < 1 then 1 else 0
  let pos (i : ℕ) : ℕ := if y i < 1 then i else 0
  have one : (∑ i ∈ range n, wrap i) = 1 :=
    (range_perm_sum y (tab_bounded p (g + 1)) (tab_inj p (g + 1))
      (fun z => if z < 1 then 1 else 0)).trans (sum_below hn)
  have disp : A y n + H p g = A x n + ∑ i ∈ range n, pos i := by
    rw [tab_height, card_eq_sum_ones, sum_filter]
    unfold A
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have hin := mem_range.mp hi
    change i - y i + (if x i < i then 1 else 0) =
      i - x i + (if y i < 1 then i else 0)
    rcases step i hin with h | ⟨h, hz⟩ <;> split_ifs <;> omega
  -- For the wrapped position i, old inversions to its right disappear
  -- and new inversions from its left appear.
  let left (i k : ℕ) : ℕ := if y i < 1 ∧ k < i then 1 else 0
  let through (i k : ℕ) : ℕ := if y i < 1 ∧ k < i + 1 then 1 else 0
  have before : (∑ i ∈ range n, ∑ k ∈ range n, left i k) =
      ∑ i ∈ range n, pos i := by
    refine sum_congr rfl ?_
    intro i hi
    by_cases h : y i < 1
    · simp only [left, pos, h, true_and, if_true]
      exact sum_below (mem_range.mp hi).le
    · simp [left, pos, show y i ≠ 0 by omega]
  have upto : (∑ i ∈ range n, ∑ k ∈ range n, through i k) =
      (∑ i ∈ range n, pos i) + 1 := by
    refine Eq.trans ?_ (congrArg (fun t : ℕ => (∑ i ∈ range n, pos i) + t) one)
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    by_cases h : y i < 1
    · simp only [through, pos, wrap, h, true_and, if_true]
      exact sum_below (mem_range.mp hi)
    · simp [through, pos, wrap, show y i ≠ 0 by omega]
  have allCols : (∑ i ∈ range n, ∑ _k ∈ range n, wrap i) = n := by
    rw [sum_comm]
    simp [one]
  have flipLeft : (∑ i ∈ range n, ∑ k ∈ range n, left k i) =
      ∑ i ∈ range n, pos i := by
    rw [sum_comm]
    exact before
  have inv : V y n + n = V x n + ((∑ i ∈ range n, pos i) + 1) +
      (∑ i ∈ range n, pos i) := by
    refine Eq.trans (congrArg (fun t : ℕ => V y n + t) allCols.symm) ?_
    rw [← upto, ← flipLeft]
    simp only [V, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    refine sum_congr rfl ?_
    intro k hk
    have yi : y i < n := tab_bounded p (g + 1) i (mem_range.mp hi)
    have yk : y k < n := tab_bounded p (g + 1) k (mem_range.mp hk)
    exact reserve_step_pair (i := i) (k := k) yi yk
      (step i (mem_range.mp hi)) (step k (mem_range.mp hk))
  have old := reserve_formula x (tab_bounded p g) (tab_inj p g)
  have new := reserve_formula y (tab_bounded p (g + 1)) (tab_inj p (g + 1))
  have hx : H p g = ((range n).filter (fun i => x i < i)).card := tab_height p g
  have hy : H p (g + 1) = ((range n).filter (fun i => y i < i)).card :=
    tab_height p (g + 1)
  rw [← hx] at old
  rw [← hy] at new
  change crossings y n + 1 + H p g + H p (g + 1) = crossings x n + n
  omega

end LX

-- EvenNumerics
namespace LX

theorem even_coarse {n h D x : ℕ}
    (size : n = 2*h+2) (target : D = 3*h^2 + 2*h + 2)
    (scan : D + x ≤ x*(2*n-x-2) + 2*(n-1)) : h ≤ x+1 := by
  by_contra low
  let k := h-x-2
  have e : h = x+2+k := by unfold k; omega
  have a : 2*n-x-2 = 3*x+10+4*k := by omega
  have b : n-1 = 2*h+1 := by omega
  rw [target, a,b,e] at scan
  nlinarith [Nat.zero_le (x*k), Nat.zero_le (k*k)]

theorem even_costs {n h D : ℕ}
    (size : n = 2*h+2) (target : D = 3*h^2 + 2*h + 2) (hh : 2 ≤ h) :
    ((h-1)*(2*n-(h-1)-2) + n + 3 = D) ∧
    (h*(2*n-h-2) + 2 = D) ∧
    ((h+1)*(2*n-(h+1)-2) + 3 = D+n) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ h by omega)
    rw [show 2*n-(h-1)-2 = 3*h+3 by omega, target,size,e,show 1+x-1=x by omega]
    ring
  · rw [show 2*n-h-2 = 3*h+2 by omega,target]
    ring
  · rw [show 2*n-(h+1)-2 = 3*h+1 by omega,target,size]
    ring

end LX

-- EvenFloor
namespace LX
open Finset

theorem prefix_length {n g k : ℕ} (p : Equiv.Perm (Fin n))
    (pos : 0 < H p g) (fwd : ∀ i, i < n → i ≤ k → i ≤ tab p g i) :
    k + 1 + H p g ≤ n := by
  have sub : (range n).filter (fun i => tab p g i < i) ⊆ Ico (k+1) n := by
    intro i hi
    obtain ⟨hi,back⟩ := mem_filter.mp hi
    have b := mem_range.mp hi
    have lt : k < i := Nat.lt_of_not_ge (fun le => back.not_ge (fwd i b le))
    exact mem_Ico.mpr ⟨lt,b⟩
  have e := card_le_card sub
  rw [← tab_height,Nat.card_Ico] at e
  omega

/-- The one-extra-turn estimate and the fixed prefix bound rule out the
last possible height below h. The fixed prefix bound follows here from
the crossings produced by shifting each prefix arrow one place. -/
theorem even_floor {n D h : ℕ} (p : Equiv.Perm (Fin n))
    (hh : 2 ≤ h) (size : n = 2*h+2) (target : D = 3*h^2+2*h+2)
    (coarse : ∀ g, g < n → D + H p g ≤ H p g * (2*n-H p g-2) + 2*(n-1))
    (extra : ∀ g, g < n → D + crossings (tab p g) n ≤ H p g*(2*n-H p g-2) + g + n)
    (scan : ∀ g i, g < n → i < n → i ≤ g+1 → tab p g i ≠ i →
      D + crossings (tab p g) n ≤ H p g*(2*n-H p g-2) + g) :
    ∀ g, g < n → h ≤ H p g := by
  intro g gn
  have a := even_coarse size target (coarse g gn)
  by_contra low
  have eq : H p g = h-1 := by omega
  have base := (even_costs size target hh).1
  have ex := extra g gn
  rw [eq] at ex
  have fixed : ∀ i, i < n → i ≤ g+1 → tab p g i = i := by
    intro i hi ig
    by_contra ne
    have s := scan g i gn hi ig ne
    rw [eq] at s
    omega
  have lim := prefix_length (k := g+1) (g := g) p (by omega)
    (fun i hi ig => (fixed i hi ig).ge)
  have prev := even_coarse size target (coarse (g+1) (by omega))
  have change := reserve_step p (by omega) g
  have touch : g+1 ≤ crossings (tab p (g+1)) n := by
    apply shifted_fixed_cost _ (by omega) (by omega)
    intro i ig
    rw [tab_shift p g 1 i (by omega) (by omega), fixed i (by omega) ig,
      Nat.mod_eq_of_lt (by omega : i+1<n)]
  omega

/-- The shifted chain forces every intermediate position fixed. This
proves the exceptional equality case directly in the uncontracted row. -/
theorem even_exception_cost {n h g : ℕ} (p : Equiv.Perm (Fin n))
    (hh : 2 ≤ h) (size : n = 2*h+2)
    (low : ∀ j, j < n → h ≤ H p j)
    (pg : 0 < g) (gn : g < n) (mg : H p g = h)
    (start : 0 < tab p g 0)
    (cost : crossings (tab p g) n + 2 ≤ g)
    (tail : ∀ j, g < j → j < n → tab p g j ≠ j)
    (fwd : ∀ i, i ≤ g → i ≤ tab p g i)
    (skip : ∀ i j, i ≤ g → i < j → j < tab p g i → tab p g j = j) :
    f p g = g ∧ crossings (tab p g) n + 2 = g ∧
    tab p g 0 = g+1 ∧ (∀ i, 1 ≤ i → i ≤ g → tab p g i = i) := by
  have lim := prefix_length (k := g) (g := g) p (by omega) (fun i _ ig => fwd i ig)
  have step := reserve_step p (by omega) g
  have lb := low (g+1) (by omega)
  obtain ⟨_,cap,cover⟩ := chain_prefix _ gn (tab_bounded p g) (tab_inj p g) start fwd skip tail
  have shift (i : ℕ) (ig : i ≤ g) : tab p (g+1) i = tab p g i + 1 := by
    have bound := (cap i ig).2
    rw [tab_shift p g 1 i (by omega) (by omega), Nat.mod_eq_of_lt (by omega : tab p g i + 1 < n)]
  have hit := shifted_chain_cost _ _ pg (by omega : g+2 < n) shift fwd cover tail
  rw [← tab_count] at hit
  have sub : (range n).filter (fun i => tab p g i = i) ⊆ Icc 1 g := by
    intro i hi
    obtain ⟨hi,fix⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    apply mem_Icc.mpr
    constructor
    · by_contra h
      have eq : i = 0 := by omega
      subst i
      omega
    exact Nat.le_of_not_lt (fun gt => tail i gt hin fix)
  have nfix := card_le_card sub
  rw [← tab_count,Nat.card_Icc] at nfix
  have eq := eq_of_subset_of_card_le sub (by rw [Nat.card_Icc,← tab_count]; omega)
  have fix (i : ℕ) (li : 1 ≤ i) (ig : i ≤ g) : tab p g i = i := by
    exact (mem_filter.mp (eq.symm ▸ mem_Icc.mpr ⟨li,ig⟩ :
      i ∈ (range n).filter (fun j => tab p g j = j))).2
  refine ⟨by omega,by omega,?_,fix⟩
  have ub := (cap 0 (by omega)).2
  by_contra h
  have e := fix (tab p g 0) start (by omega)
  have conflict := tab_inj p g (tab p g 0) 0 (by omega) (by omega) e
  omega

end LX

-- EvenMean
namespace LX
open Finset

variable {n m h : ℕ}

/-- In even size the total height falls short of the constant height m by m. -/
theorem even_mean_sum (H : ℕ → ℕ) (hm : 1 ≤ m) (size : n = 2 * m)
    (mean : 2 * (∑ g ∈ range n, H g) = n * (n - 1)) :
    (∑ g ∈ range n, H g) + m = n * m := by
  have twice : 2 * (n * m) = n * n := by
    rw [Nat.mul_left_comm, ← size]
  have total : n * (n - 1) + n = n * n := by
    rw [← Nat.mul_succ, show (n - 1).succ = n by omega]
  omega

/-- In particular every lower bound on the heights, including the minimum,
is strictly below m. -/
theorem even_min_lt (H : ℕ → ℕ) (hm : 1 ≤ m) (size : n = 2 * m)
    (mean : 2 * (∑ g ∈ range n, H g) = n * (n - 1))
    (low : ∀ g, g < n → h ≤ H g) : h < m := by
  have total := even_mean_sum H hm size mean
  by_contra bad
  have le : (∑ _g ∈ range n, m) ≤ ∑ g ∈ range n, H g := by
    refine sum_le_sum ?_
    intro g hg
    exact le_trans (Nat.le_of_not_lt bad) (low g (mem_range.mp hg))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at le
  omega

/-- Each unit above h+1 requires an extra gap of height h. -/
theorem even_min_count (H : ℕ → ℕ) (size : n = 2 * h + 2)
    (mean : 2 * (∑ g ∈ range n, H g) = n * (n - 1))
    (low : ∀ g, g < n → h ≤ H g) :
    ((range n).filter (fun g => H g = h)).card =
      h + 1 + ∑ g ∈ range n, (H g - (h + 1)) := by
  have total := even_mean_sum H (m := h + 1) (by omega) (by omega) mean
  have balance : (∑ g ∈ range n, (H g + (if H g = h then 1 else 0))) =
      ∑ g ∈ range n, (h + 1 + (H g - (h + 1))) := by
    refine sum_congr rfl ?_
    intro g hg
    have bound := low g (mem_range.mp hg)
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← card_eq_sum_ones] at balance
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at balance
  omega

theorem even_min_card_ge (H : ℕ → ℕ) (size : n = 2 * h + 2)
    (mean : 2 * (∑ g ∈ range n, H g) = n * (n - 1))
    (low : ∀ g, g < n → h ≤ H g) :
    h + 1 ≤ ((range n).filter (fun g => H g = h)).card := by
  rw [even_min_count H size mean low]
  exact Nat.le_add_right _ _

theorem even_min_card_eq (H : ℕ → ℕ) (size : n = 2 * h + 2)
    (mean : 2 * (∑ g ∈ range n, H g) = n * (n - 1))
    (low : ∀ g, g < n → h ≤ H g)
    (cap : ((range n).filter (fun g => H g = h)).card ≤ h + 1) :
    ((range n).filter (fun g => H g = h)).card = h + 1 ∧
      ∀ g, g < n → H g ≤ h + 1 := by
  have count := even_min_count H size mean low
  refine ⟨by omega, ?_⟩
  intro g hg
  have le := single_le_sum (f := fun i => H i - (h + 1))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hg)
  omega

theorem even_exists_min (H : ℕ → ℕ) (hm : 1 ≤ m) (size : n = 2 * m)
    (mean : 2 * (∑ g ∈ range n, H g) = n * (n - 1))
    (low : ∀ g, g < n → m - 1 ≤ H g) :
    ∃ g, g < n ∧ H g = m - 1 := by
  have ge := even_min_card_ge H (h := m - 1) (by omega) mean low
  obtain ⟨g, hg⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) ge)
  exact ⟨g, mem_range.mp (mem_filter.mp hg).1, (mem_filter.mp hg).2⟩

end LX

-- CountMin
namespace LX
open Finset

/-- Encode all minima except the first by backward positions in its
table. The unique arrow to zero encodes the initial gap. If that gap
were absent from the minimum set, this slot would remain unused. -/
theorem even_count_minima {n h d t : ℕ} (p : Equiv.Perm (Fin n))
    (size : n = 2*h+2) (hd : d < n) (init : tab p d 0 = 0)
    (ht : t < n) (minT : H p t = h)
    (low : ∀ g, g < n → h ≤ H p g)
    (least : ∀ g, g < n → H p g = h → t ≤ g)
    (rep : ∀ g, t < g → g < n → H p g = h → g ≠ d → 0 < b p g) :
    H p d = h ∧ ((range n).filter (fun g => H p g = h)).card = h+1 ∧
    (∀ g, g < n → H p g ≤ h+1) := by
  let M := (range n).filter (fun g => H p g = h)
  let T := (range n).filter (fun i => tab p t i < i)
  let tag (i : ℕ) := if tab p t i = 0 then d else i - tab p 0 i
  let W := insert t (T.image tag)
  have dw : d ∈ W := by
    by_cases e : t = d
    · exact mem_insert.mpr (Or.inl e.symm)
    obtain ⟨i,hi,zero⟩ := arc_preimage (tab p t) (tab_inj p t) (range n)
      (fun _ h => mem_range.mp h)
      (fun j hj => mem_range.mpr (tab_bounded p t j (mem_range.mp hj))) 0
      (mem_range.mpr (by omega))
    have ne : i ≠ 0 := by
      intro eq
      subst i
      exact e (tab_first p hd init t ht zero)
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩,
      by simp [tag,zero]⟩))
  have sub : M ⊆ W := by
    intro g hg
    obtain ⟨gn,mg⟩ := mem_filter.mp hg
    have hn := mem_range.mp gn
    have tg := least g hn mg
    rcases tg.eq_or_lt with eq | gt
    · exact mem_insert.mpr (Or.inl eq.symm)
    by_cases e : g = d
    · exact e.symm ▸ dw
    obtain ⟨i,gi,hi,fix⟩ := (tab_rep p g (by omega) hn).mp (rep g gt hn mg e)
    obtain ⟨pos,back,diff⟩ := (tab_rep_iff p g i (by omega) hn hi).mp ⟨gi,fix⟩
    have step := tab_shift p 0 t i (by omega) hi
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : tab p 0 i + t < n)] at step
    have nz : tab p t i ≠ 0 := by omega
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega⟩,by simp [tag,nz,diff]⟩))
  have tw : T.card = h := (tab_height p t).symm.trans minT
  have upper : W.card ≤ h+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans tw.le) 1)
  have cap : M.card ≤ h+1 := (card_le_card sub).trans upper
  obtain ⟨card,allH⟩ := even_min_card_eq (H p) size (height_mean p) low cap
  have eq : M = W := eq_of_subset_of_card_le sub (upper.trans card.ge)
  have dm : d ∈ M := eq.symm ▸ dw
  exact ⟨(mem_filter.mp dm).2, card, allH⟩

end LX

-- EvenBudget
namespace LX
open Finset

/-- The noninitial minima exhaust the representative budget. -/
theorem even_budget (H b : ℕ → ℕ) {n h d : ℕ} (hd : d < n) (dm : H d = h)
    (card : ((range n).filter (fun g => H g = h)).card = h + 1)
    (h0 : H 0 ≤ h + 1)
    (budget : (∑ g ∈ range n, b g) + (if d = 0 then 0 else 1) = H 0)
    (pay : ∀ g, g < n → H g = h → g ≠ d → 0 < b g) :
    ∀ g, g < n → b g ≤ 1 ∧ (0 < b g → H g = h) := by
  let M := (range n).filter (fun g => H g = h)
  let cost (g : ℕ) := if g ∈ M.erase d then 1 else 0
  have md : d ∈ M := mem_filter.mpr ⟨mem_range.mpr hd, dm⟩
  have sub : M.erase d ⊆ range n := fun _ hg =>
    (mem_filter.mp (mem_erase.mp hg).2).1
  have total : (∑ g ∈ range n, cost g) = h := by
    change M.card = h + 1 at card
    unfold cost
    rw [← sum_filter, filter_mem_eq_of_subset sub, ← card_eq_sum_ones,
      card_erase_of_mem md, card, Nat.add_sub_cancel]
  have le : ∀ g ∈ range n, cost g ≤ b g := by
    intro g hg
    unfold cost
    split
    next hm =>
      obtain ⟨ne, mem⟩ := mem_erase.mp hm
      exact pay g (mem_range.mp hg) (mem_filter.mp mem).2 ne
    next => exact Nat.zero_le _
  have eq : (∑ g ∈ range n, cost g) = ∑ g ∈ range n, b g := by
    refine le_antisymm (sum_le_sum le) ?_
    rw [total]
    split at budget
    next dz =>
      rw [dz] at dm
      omega
    next => omega
  intro g gn
  rw [← (sum_eq_sum_iff_of_le le).mp eq g (mem_range.mpr gn)]
  unfold cost
  split
  next hm => exact ⟨le_rfl, fun _ => (mem_filter.mp (mem_erase.mp hm).2).2⟩
  next => omega

/-- At an exceptional minimum with g fixed positions, the preceding height
is h + g - 1. Since heights rise by at most one, all earlier positive gaps
are strictly above the minimum. -/
theorem even_exception_least (H f : ℕ → ℕ) {n h g : ℕ}
    (step : ∀ j, H (j + 1) + f (j + 1) = H j + 1)
    (pos : 0 < g) (gn : g < n) (mg : H g = h) (fg : f g = g)
    (low : ∀ i, i < n → h ≤ H i) (nz : H 0 ≠ h) :
    (∀ i, i < n → H i = h → g ≤ i) ∧
    (∀ i, 1 ≤ i → i < g → h + i ≤ H i) := by
  have last := step (g - 1)
  rw [show g - 1 + 1 = g by omega, mg, fg] at last
  have bound : ∀ i, 1 ≤ i → i < g → h + i ≤ H i := by
    intro i _ ig
    have rise : ∀ j, i ≤ j → H j + i ≤ H i + j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih =>
        have up := step j
        omega
    have upper := rise (g - 1) (by omega)
    omega
  refine ⟨?_, bound⟩
  intro i _ mi
  by_contra lt
  have above : h < H 0 := lt_of_le_of_ne (low 0 (by omega)) (Ne.symm nz)
  by_cases iz : i = 0
  · rw [iz] at mi
    omega
  have bi := bound i (by omega) (by omega)
  omega

end LX

-- EvenImpossible
namespace LX
open Finset

variable {n : ℕ}

/-- Without an exceptional minimum, every representative is unique at its
gap and belongs to a minimum. The prefix at gap one then forces every
occurrence of gap two to be a representative, against the height step. -/
theorem even_impossible (p : Equiv.Perm (Fin n)) {h : ℕ}
    (hh : 2 ≤ h) (size : n = 2 * h + 2)
    (profile : ∀ g, g < n → h ≤ H p g ∧ H p g ≤ h + 1)
    (zero : H p 0 = h → tab p 0 0 = 0 ∧ tab p 0 1 = 1)
    (one : H p 1 = h + 1)
    (once : ∀ g, g < n → b p g ≤ 1 ∧ (0 < b p g → H p g = h))
    (initial : tab p 1 0 ≠ 0)
    (skip : 0 < f p 1 → b p 1 = 0 →
      ∀ i j, i ≤ 1 → i < j → j < tab p 1 i → tab p 1 j = j) : False := by
  have hn : 0 < n := by omega
  have hn₁ : 1 < n := by omega
  have hn₂ : 2 < n := by omega
  have pair :
      (tab p 1 0 = 1 ∧ tab p 1 1 = 2) ∨ (tab p 1 0 = 2 ∧ tab p 1 1 = 1) := by
    by_cases low : H p 0 = h
    · obtain ⟨p₀, p₁⟩ := zero low
      exact Or.inl ⟨(tab_unit_nowrap_iff p 0 0 hn₁ hn₁).mp p₀,
        (tab_unit_nowrap_iff p 0 1 hn₁ hn₂).mp p₁⟩
    have bounds := profile 0 hn
    have step : H p 1 + f p 1 = H p 0 + 1 := height_step p hn 0
    have present : 0 < f p 1 := by omega
    have none : b p 1 = 0 := by
      by_contra ne
      have bad := (once 1 hn₁).2 (Nat.pos_of_ne_zero ne)
      omega
    have tail := (tab_b_zero_iff p 1 (by omega) hn₁).mp none
    obtain ⟨i, hi, fixed⟩ := (tab_f_pos_iff p 1).mp present
    have atOne : tab p 1 1 = 1 := by
      have le : i ≤ 1 := by
        by_contra bad
        exact tail i (by omega) hi fixed
      have ne : i ≠ 0 := by
        intro e
        rw [e] at fixed
        exact initial fixed
      rw [show i = 1 by omega] at fixed
      exact fixed
    have ne : tab p 1 0 ≠ 1 := by
      intro eq
      have bad := tab_inj p 1 0 1 hn hn₁ (eq.trans atOne.symm)
      omega
    have cap : tab p 1 0 ≤ 2 := by
      by_contra bad
      exact tail 2 (by omega) hn₂ (skip present none 0 2 (by omega) (by omega) (by omega))
    exact Or.inr ⟨by omega, atOne⟩
  -- The first two images at gap two are 2 and 3 in some order.
  have shift (i : ℕ) (hi : i ≤ 1) (cap : tab p 1 i ≤ 2) :
      tab p 2 i = tab p 1 i + 1 :=
    chain_translate (tab p) (tab_shift p) (g := 1) (b := 2) (i := i)
      (by omega) (by omega) (by omega) cap
  have s₀ := shift 0 (by omega) (by omega)
  have s₁ := shift 1 (by omega) (by omega)
  have beyond (i : ℕ) (hi : i < n) (fixed : tab p 2 i = i) : 2 < i := by
    have ne₀ : i ≠ 0 := by
      intro eq
      rw [eq] at fixed
      omega
    have ne₁ : i ≠ 1 := by
      intro eq
      rw [eq] at fixed
      omega
    by_contra bad
    rcases pair with a | a
    · exact ne₀ (tab_inj p 2 i 0 hi hn (by omega))
    · exact ne₁ (tab_inj p 2 i 1 hi hn₁ (by omega))
  have count : b p 2 = f p 2 := by
    rw [tab_b_count p 2 (by omega) hn₂, tab_count]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    exact ⟨And.right, fun e => ⟨beyond i (mem_range.mp hi) e, e⟩⟩
  have step : H p 2 + f p 2 = H p 1 + 1 := height_step p hn 1
  have bounds := profile 2 hn₂
  obtain ⟨cap, low⟩ := once 2 hn₂
  have min₂ := low (by omega)
  omega

end LX

-- EvenMatch
namespace LX

variable {n h : ℕ}

/-- At gap two the first four labels are prescribed and the suffix is reflected. -/
def evenRow (p : Equiv.Perm (Fin n)) : Prop :=
  tab p 2 0 = 3 ∧ tab p 2 1 = 1 ∧ tab p 2 2 = 2 ∧ tab p 2 3 = 0 ∧
  ∀ i, 4 ≤ i → i < n → tab p 2 i + i = 4 + (n - 1)

/-- The two fixed points leave no excess at gap two. In the resulting
matching each consecutive pair contributes a fixed point at gap three. -/
theorem even_match (p : Equiv.Perm (Fin n)) (hh : 2 ≤ h) (size : n = 2 * h + 2)
    (nf : ∀ i j, i < j → j < n → j ≤ tab p 2 i → tab p 2 i < tab p 2 j → False)
    (nb : ∀ i j, i < j → j < n → tab p 2 i < tab p 2 j → tab p 2 j < i → False)
    (height : H p 2 = h) (fixed : f p 2 = 2) (few : f p 3 ≤ 1)
    (zero : tab p 2 0 = 3) (one : tab p 2 1 = 1) (two : tab p 2 2 = 2)
    (tail : ∀ j, 2 < j → j < n → tab p 2 j ≠ j) : evenRow p := by
  have noExcess := excess_zero (tab p 2) (tab_bounded p 2) (tab_inj p 2) nf (by
    rw [← tab_height, ← tab_count, height, fixed]
    exact size.symm)
  have inv := no_excess_involution (tab p 2) (tab_bounded p 2) (tab_inj p 2) nf nb noExcess
  have three := inv 0 (by omega)
  rw [zero] at three
  refine ⟨zero, one, two, three, ?_⟩
  have maps : ∀ i, 4 ≤ i → i ≤ n - 1 → 4 ≤ tab p 2 i ∧ tab p 2 i ≤ n - 1 := by
    intro i lo hi
    have bound := tab_bounded p 2 i (by omega)
    refine ⟨?_, by omega⟩
    have back := inv i (by omega)
    by_contra small
    have cases_i : tab p 2 i = 0 ∨ tab p 2 i = 1 ∨ tab p 2 i = 2 ∨ tab p 2 i = 3 := by
      omega
    rcases cases_i with e | e | e | e <;> rw [e] at back <;> omega
  have short : ∀ i, 4 ≤ i → i ≤ n - 1 → i ≤ tab p 2 i → tab p 2 i ≤ i + 1 →
      i + 1 < n ∧ tab p 3 (i + 1) = i + 1 := by
    intro i lo hi fwd unit
    have ne := tail i (by omega) (by omega)
    have edge : tab p 2 i = i + 1 := by omega
    have bound := tab_bounded p 2 i (by omega)
    have hn : i + 1 < n := by omega
    have back := inv i (by omega)
    rw [edge] at back
    refine ⟨hn, ?_⟩
    change tab p (2 + 1) (i + 1) = i + 1
    rw [tab_shift p 2 1 (i + 1) (by omega) hn, back, Nat.mod_eq_of_lt hn]
  intro i lo hi
  refine nested (tab p 2) maps (fun j _ hj => inv j (by omega)) ?_ ?_ i lo (by omega)
  · intro j k _ jk jk' cross hk
    exact nf j k jk (by omega) jk'.le cross
  · intro j k lj hj lk hk fj sj fk sk
    obtain ⟨jn, jfix⟩ := short j lj hj fj sj
    obtain ⟨kn, kfix⟩ := short k lk hk fk sk
    exact Nat.add_right_cancel (tab_f_unique p 3 few (j + 1) (k + 1) jn kn jfix kfix)

theorem evenRow_unique {p r : Equiv.Perm (Fin n)} (hp : evenRow p) (hr : evenRow r) :
    p = r := by
  obtain ⟨p0, p1, p2, p3, pt⟩ := hp
  obtain ⟨r0, r1, r2, r3, rt⟩ := hr
  apply tab_ext 2
  intro i hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega
  rcases cases_i with rfl | rfl | rfl | rfl | lo
  · exact p0.trans r0.symm
  · exact p1.trans r1.symm
  · exact p2.trans r2.symm
  · exact p3.trans r3.symm
  · exact Nat.add_right_cancel ((pt i lo hi).trans (rt i lo hi).symm)

end LX

-- EvenClass
namespace LX
open Finset

/-- A farthest permutation in even degree must give the unique exceptional
minimum at gap two. The two-height count is forced in both branches. -/
theorem even_classify {n h D : ℕ} (p : Equiv.Perm (Fin n))
    (hh : 2 ≤ h) (size : n = 2*h+2) (target : D = 3*h^2+2*h+2)
    (coarse : ∀ g, g < n → D + H p g ≤ H p g * (2*n-H p g-2) + 2*(n-1))
    (extra : ∀ g, g < n → D + crossings (tab p g) n ≤ H p g*(2*n-H p g-2) + g + n)
    (scan : ∀ g i, g < n → i < n → i ≤ g+1 → tab p g i ≠ i →
      D + crossings (tab p g) n ≤ H p g*(2*n-H p g-2) + g)
    (refined : ∀ g, 0 < g → g < n → 2 ≤ H p g → 0 < f p g → tab p g 0 ≠ 0 →
      (∀ j, g < j → j < n → tab p g j ≠ j) →
      H p g*(2*n-H p g-2) + g < D + crossings (tab p g) n + n →
      (∀ i, i ≤ g → i ≤ tab p g i) ∧
      (∀ i j, i ≤ g → i < j → j < tab p g i → tab p g j = j)) :
    evenRow p := by
  have hn : 0 < n := by omega
  obtain ⟨d,hd,init,first⟩ := tab_initial p hn
  have low := even_floor p hh size target coarse extra scan
  obtain ⟨_,base,high⟩ := even_costs size target hh
  have early (g : ℕ) (small : g ≤ 1) (mg : H p g = h) :
      ∀ i, i ≤ g+1 → tab p g i = i := by
    intro i ig
    by_contra ne
    have e := scan g i (by omega) (by omega) ig ne
    rw [mg] at e
    omega
  have zero : H p 0 = h → tab p 0 0 = 0 ∧ tab p 0 1 = 1 :=
    fun mg => ⟨early 0 (by omega) mg 0 (by omega),early 0 (by omega) mg 1 le_rfl⟩
  -- A missed noninitial minimum is a shifted exceptional chain.
  have exceptional (g : ℕ) (gn : g < n) (mg : H p g = h) (ne : g ≠ d) (no : b p g = 0) :
      2 ≤ g ∧ f p g = g ∧ crossings (tab p g) n + 2 = g ∧
      tab p g 0 = g+1 ∧ (∀ i, 1 ≤ i → i ≤ g → tab p g i = i) ∧
      (∀ j, g < j → j < n → tab p g j ≠ j) ∧
      (∀ i, i < n → H p i = h → g ≤ i) := by
    have nz : tab p g 0 ≠ 0 := fun e => ne (first g gn e)
    have s := scan g 0 gn hn (by omega) nz
    rw [mg] at s
    have pg : 0 < g := by omega
    have prev := height_step p hn (g-1)
    rw [show g-1+1=g by omega] at prev
    have lb := low (g-1) (by omega)
    have tail := (tab_b_zero_iff p g pg gn).mp no
    obtain ⟨fw,sk⟩ := refined g pg gn (by omega) (by omega) nz tail (by rw [mg]; omega)
    obtain ⟨fg,cost,jump,fix⟩ := even_exception_cost p hh size low pg gn mg
      (Nat.pos_of_ne_zero nz) (by omega) tail fw sk
    have zeroHigh : H p 0 ≠ h := by
      intro mg0
      have e := tab_shift p 0 g 0 (by omega) hn
      rw [Nat.zero_add,(zero mg0).1,Nat.zero_add,Nat.mod_eq_of_lt gn] at e
      omega
    have least := (even_exception_least (H p) (f p) (height_step p hn) pg gn mg fg low zeroHigh).1
    exact ⟨by omega,fg,cost,jump,fix,tail,least⟩
  by_cases ex : ∃ g, g < n ∧ H p g = h ∧ g ≠ d ∧ b p g = 0
  · obtain ⟨g,gn,mg,ne,no⟩ := ex
    obtain ⟨lo,fg,cost,jump,fix,tail,least⟩ := exceptional g gn mg ne no
    have rep (i : ℕ) (gi : g < i) (hi : i < n) (mi : H p i = h) (ni : i ≠ d) :
        0 < b p i := by
      by_contra hno
      have first' := (exceptional i hi mi ni (by omega)).2.2.2.2.2.2
      exact gi.not_ge (first' g gn mg)
    obtain ⟨_,_,upper⟩ := even_count_minima p size hd init gn mg low least rep
    have prev := height_step p hn (g-1)
    rw [show g-1+1=g by omega] at prev
    have ub := upper (g-1) (by omega)
    have eq : g = 2 := by omega
    subst g
    obtain ⟨nf,nb⟩ := no_crossings (tab p 2) (n := n) (by omega)
    have next : H p 3 + f p 3 = H p 2 + 1 := height_step p hn 2
    have lb := low 3 (by omega)
    exact even_match p hh size nf nb mg fg (by omega) jump
      (fix 1 le_rfl (by omega)) (fix 2 (by omega) le_rfl) tail
  -- With no exception every noninitial minimum has a representative.
  have pay (g : ℕ) (gn : g < n) (mg : H p g = h) (ne : g ≠ d) : 0 < b p g :=
    Nat.pos_of_ne_zero (fun no => ex ⟨g,gn,mg,ne,no⟩)
  let M := (range n).filter (fun g => H p g = h)
  have nonempty : M.Nonempty := card_pos.mp <|
    (Nat.succ_pos h).trans_le (even_min_card_ge _ size (height_mean p) low)
  let t := M.min' nonempty
  obtain ⟨tin,mt⟩ := mem_filter.mp (M.min'_mem nonempty)
  have least : ∀ g, g < n → H p g = h → t ≤ g :=
    fun g gn mg => M.min'_le g (mem_filter.mpr ⟨mem_range.mpr gn,mg⟩)
  obtain ⟨dm,card,upper⟩ := even_count_minima p size hd init (mem_range.mp tin) mt low
    least (fun g _ => pay g)
  have once := even_budget (H p) (b p) hd dm card (upper 0 hn) (tab_budget p hd init) pay
  have hi1 : H p 1 = h+1 := by
    have lower := low 1 (by omega)
    have higher := upper 1 (by omega)
    by_contra ne
    have all := early 1 le_rfl (by omega)
    have sub : range 3 ⊆ (range n).filter (fun i => tab p 1 i = i) := by
      intro i hi
      have il := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),all i (by omega)⟩
    have ge := card_le_card sub
    rw [card_range,← tab_count] at ge
    have hstep : H p 1 + f p 1 = H p 0 + 1 := height_step p hn 0
    have bound := upper 0 hn
    omega
  have noninit : tab p 1 0 ≠ 0 := by
    intro e
    have eq := first 1 (by omega) e
    subst d
    omega
  exfalso
  apply even_impossible p hh size (fun g gn => ⟨low g gn,upper g gn⟩) zero hi1 once noninit
  intro pres no
  have tail := (tab_b_zero_iff p 1 (by omega) (by omega)).mp no
  exact (refined 1 (by omega) (by omega) (by omega) pres noninit tail (by rw [hi1]; omega)).2

end LX

-- Principles
namespace LX
open OMA.S_oeis_a186144

/-- The numerical lower bound on the directed diameter in the two parities. -/
def DiameterBound : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let m := n / 2
    (if Even n then 3*m^2 + 3 - 4*m else 3*m^2 + 1 - m) ≤ diam n

/-- Coarse and single-turn upper estimates. All the quantities appearing
in the tests are defined from the shifted permutation. -/
def FirstScan : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (p : Equiv.Perm (Fin n)) (g : ℕ), g < n →
    let d := OMA.S_oeis_a186144.dist n p⁻¹
    let h := H p g
    let r := tab p g
    let T := h*(2*n-h-2) + g + V r n + h
    d + h ≤ h*(2*n-h-2) + 2*(n-1) ∧
    d + 2*A r n ≤ T + n ∧
    (∀ i, i < n → i ≤ g+1 → r i ≠ i → d + 2*A r n ≤ T)

/-- The refined scan test in the form needed at a present noninitial gap.
An improvement by a turn can fail only on a forward chain. -/
def SecondScan : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (p : Equiv.Perm (Fin n)) (g : ℕ), 0 < g → g < n →
    let d := OMA.S_oeis_a186144.dist n p⁻¹
    let h := H p g
    let r := tab p g
    2 ≤ h → 0 < f p g → r 0 ≠ 0 → (∀ j, g < j → j < n → r j ≠ j) →
    h*(2*n-h-2) + g + V r n + h < d + 2*A r n + n →
    (∀ i, i ≤ g → i ≤ r i) ∧ (∀ i j, i ≤ g → i < j → j < r i → r j = j)

theorem even_from_scans (first : FirstScan) (second : SecondScan)
    {n h D : ℕ} (hh : 2 ≤ h) (size : n = 2*h+2)
    (target : D = 3*h^2+2*h+2) (lower : D ≤ diam n) : a n = 1 := by
  have hn : 6 ≤ n := by omega
  have classify (p : Equiv.Perm (Fin n)) (far : D ≤ OMA.S_oeis_a186144.dist n p⁻¹) :
      evenRow p := by
    have res (g : ℕ) : V (tab p g) n + H p g + crossings (tab p g) n = 2*A (tab p g) n := by
      rw [tab_height]
      exact reserve_formula _ (tab_bounded p g) (tab_inj p g)
    apply even_classify p hh size target
    · intro g gn
      exact (Nat.add_le_add_right far _).trans (first n hn p g gn).1
    · intro g gn
      have bound := (first n hn p g gn).2.1
      have e := res g
      omega
    · intro g i gn hi ig ne
      have bound := (first n hn p g gn).2.2 i hi ig ne
      have e := res g
      omega
    · intro g pg gn h f ne tail early
      have e := res g
      exact second n hn p g pg gn h f ne tail (by omega)
  exact a_eq_one_of_unique lower (fun p r hp hr => evenRow_unique (classify p hp) (classify r hr))

theorem odd_from_scans (first : FirstScan) (second : SecondScan)
    {n m D : ℕ} (hm : 3 ≤ m) (size : n = 2*m+1)
    (target : D + m = 3*m^2+1) (lower : D ≤ diam n) : a n = 2 := by
  have hn : 6 ≤ n := by omega
  apply odd_of_scans hm size target lower
  · intro p far g gn
    exact (Nat.add_le_add_right far _).trans (first n hn p g gn).1
  · intro p far g i gn hi ig ne
    exact (Nat.add_le_add_right far _).trans ((first n hn p g gn).2.2 i hi ig ne)
  · intro p far g pg gn h f ne tail early
    exact second n hn p g pg gn h f ne tail (by omega)

/-- From the published diameter lower bound and two scan estimates,
the number of farthest vertices is completely determined in every
degree at least six. There is no assumption about the extremal rows. -/
theorem classification (lower : DiameterBound) (first : FirstScan) (second : SecondScan) :
    ∀ n : ℕ, 6 ≤ n → a n = if Even n then 1 else 2 := by
  intro n hn
  have lb := lower n hn
  dsimp only at lb
  split
  next ev =>
    rw [if_pos ev] at lb
    obtain ⟨k,hk⟩ := ev
    have size : n = 2*(k-1)+2 := by omega
    rw [show n/2=k by omega] at lb
    apply even_from_scans first second (by omega) size _ lb
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [hu,show 1+u-1=u by omega]
    have e : 3*(1+u)^2 + 3 = (3*u^2+2*u+2) + 4*(1+u) := by ring
    rw [e,Nat.add_sub_cancel]
  next odd =>
    rw [if_neg odd] at lb
    have size : n = 2*(n/2)+1 := by
      by_contra h
      exact odd ⟨n/2, by omega⟩
    apply odd_from_scans first second (by omega) size _ lb
    exact Nat.sub_add_cancel (by nlinarith [Nat.zero_le (n/2-1)])

end LX

-- Bellman
namespace LX

open Equiv OMA.S_oeis_a186144

/-- A score satisfying the two sorting recurrences measures directed distance
to the identity. The generators act on the right, so a sorting word for `p`
has product `p⁻¹`. -/
theorem score_eq_dist {n : ℕ} (s : Perm (Fin n) → ℕ)
    (zero : ∀ p, s p = 0 ↔ p = 1)
    (law : ∀ p, p ≠ 1 → s p = min (s (p * t n)) (s (p * finRotate n)) + 1)
    (p : Perm (Fin n)) : s p = OMA.S_oeis_a186144.dist n p⁻¹ := by
  have step (q g : Perm (Fin n)) (hg : g = t n ∨ g = finRotate n) :
      s q ≤ s (q * g) + 1 := by
    by_cases hq : q = 1
    · rw [(zero q).mpr hq]
      exact Nat.zero_le _
    rw [law q hq]
    apply Nat.add_le_add_right
    rcases hg with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have lower (l : List (Perm (Fin n))) (hl : ∀ g ∈ l, g = t n ∨ g = finRotate n) :
      s l.prod⁻¹ ≤ l.length := by
    induction l with
    | nil => simp only [List.prod_nil, inv_one, (zero 1).mpr rfl, List.length_nil, le_refl]
    | cons g l ih =>
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem g hx))
      have hs := step (g * l.prod)⁻¹ g (hl g List.mem_cons_self)
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] at hs
      rw [List.prod_cons, mul_inv_rev, List.length_cons]
      exact hs.trans (Nat.add_le_add_right ht 1)
  have witness (k : ℕ) (q : Perm (Fin n)) (h : s q = k) : k ∈ wordLengths n q⁻¹ := by
    induction k using Nat.strongRecOn generalizing q with
    | ind k ih =>
      by_cases hq : q = 1
      · exact ⟨[], ((zero q).mpr hq).symm.trans h, by simp, by rw [hq, List.prod_nil, inv_one]⟩
      have nextGen : ∃ g : Perm (Fin n), (g = t n ∨ g = finRotate n) ∧
          k = s (q * g) + 1 := by
        rw [← h, law q hq]
        rcases le_total (s (q * t n)) (s (q * finRotate n)) with ht | hr
        · exact ⟨t n, Or.inl rfl, by rw [min_eq_left ht]⟩
        · exact ⟨finRotate n, Or.inr rfl, by rw [min_eq_right hr]⟩
      obtain ⟨g, hg, hk⟩ := nextGen
      have lt : s (q * g) < k := by
        rw [hk]
        exact Nat.lt_succ_self _
      obtain ⟨l, hlen, hl, hprod⟩ := ih _ lt (q * g) rfl
      refine ⟨g :: l, by rw [List.length_cons, hlen, hk], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hg
        · exact hl x hx
      · rw [List.prod_cons, hprod, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  change s p = sInf (wordLengths n p⁻¹)
  have hw := witness (s p) p rfl
  refine le_antisymm ?_ (Nat.sInf_le hw)
  have hne : (wordLengths n p⁻¹).Nonempty := ⟨_, hw⟩
  obtain ⟨l, hlen, hl, hprod⟩ := Nat.sInf_mem hne
  simpa only [hprod, inv_inv, hlen] using lower l hl

end LX

-- FiveTable
namespace LX

/-- Four bits per row in the order 125*a+25*b+5*c+d.
The fifth entry is determined by the first four. Unused slots are zero.
The identities below check the distances independently of their origin. -/
def score5 (a b c d : ℕ) : ℕ :=
  (0x00000000000000000000000000000000000000aa0080400930000000006500000070080808000000007090600700000082000000000880070700710000000000000000000099008030082000000000000000000000000000005400000000006000a500900090400000600070000090800009300000070080807000000000000000540000008009090800004300000000005000a4009000000000000000000000000000600a500060000000000970000709050070000008700000000000000080a06008000000930000a05000005000600000a08000500a4000500000000008600000000000000000000000000000a800b0700710000000000000000000099007080082000000000a4000000600709070000000060905006000000760000000009700b06006000000000000000000000000000000000000000 >>>
    (4 * (125*a + 25*b + 5*c + d))) % 16

def check5 (a b c d e : ℕ) : Bool :=
  let k := 10000*a + 1000*b + 100*c + 10*d + e
  let s := score5 a b c d
  decide ((s = 0 ↔ k = 1234) ∧
    (k ≠ 1234 → s = min (score5 b a c d) (score5 b c d e) + 1) ∧
    s ≤ 11 ∧ (s = 11 ↔ k = 10342 ∨ k = 1342))

def allFive (v : ℕ → Bool) : Bool :=
  v 0 && v 1 && v 2 && v 3 && v 4

theorem allFive_spec {v : ℕ → Bool} (h : allFive v = true) (x : ℕ) (hx : x < 5) :
    v x = true := by
  simp only [allFive, Bool.and_eq_true] at h
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

set_option maxHeartbeats 2000000 in
/-- Check both directed neighbors, the unique zero, the upper bound and
the precise final layer for all 120 rows in the Lean kernel. -/
theorem five_table :
    (allFive fun a =>
     allFive fun b => (a == b) ||
     allFive fun c => (a == c || b == c) ||
     allFive fun d => (a == d || b == d || c == d) ||
     allFive fun e => (a == e || b == e || c == e || d == e) ||
       check5 a b c d e) = true := by
  decide

theorem five_table_spec {a b c d e : ℕ}
    (a5 : a < 5) (b5 : b < 5) (c5 : c < 5) (d5 : d < 5) (e5 : e < 5)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (de : d ≠ e) :
    let k := 10000*a + 1000*b + 100*c + 10*d + e
    let s := score5 a b c d
    (s = 0 ↔ k = 1234) ∧
    (k ≠ 1234 → s = min (score5 b a c d) (score5 b c d e) + 1) ∧
    s ≤ 11 ∧ (s = 11 ↔ k = 10342 ∨ k = 1342) := by
  have h := allFive_spec (allFive_spec five_table a a5) b b5
  rw [Bool.or_eq_true] at h
  have hc := allFive_spec (h.resolve_left (by simpa using ab)) c c5
  rw [Bool.or_eq_true] at hc
  have hd := allFive_spec (hc.resolve_left (by simp [ac,bc])) d d5
  rw [Bool.or_eq_true] at hd
  have he := allFive_spec (hd.resolve_left (by simp [ad,bd,cd])) e e5
  rw [Bool.or_eq_true] at he
  exact of_decide_eq_true (he.resolve_left (by simp [ae,be,ce,de]))

end LX

-- FiveWitness
namespace LX

open Equiv OMA.S_oeis_a186144

/-- The five images in order, read as decimal digits with a possible leading zero. -/
def code5 (p : Perm (Fin 5)) : ℕ :=
  10000 * (p 0).val + 1000 * (p 1).val + 100 * (p 2).val + 10 * (p 3).val + (p 4).val

theorem code5_injective : Function.Injective code5 := by
  have expand (p : Perm (Fin 5)) :
      code5 p = 10 * (10 * (10 * (10 * (p 0).val + (p 1).val) + (p 2).val) +
        (p 3).val) + (p 4).val := by
    unfold code5
    omega
  have digit {a b : ℕ} {x y : Fin 5}
      (h : 10 * a + x.val = 10 * b + y.val) : a = b ∧ x = y := by omega
  intro p q h
  rw [expand p, expand q] at h
  obtain ⟨h3, e4⟩ := digit h
  obtain ⟨h2, e3⟩ := digit h3
  obtain ⟨h1, e2⟩ := digit h2
  obtain ⟨h0, e1⟩ := digit h1
  apply Equiv.ext
  intro i
  fin_cases i
  · exact Fin.ext h0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

theorem code5_eq_1234 (p : Perm (Fin 5)) : code5 p = 1234 ↔ p = 1 := by
  change code5 p = code5 1 ↔ p = 1
  exact code5_injective.eq_iff

/-- The two codes describe inverse permutations, so their inverses are the
vertices in the filter defining the count. -/
theorem five_card_count
    (ub : ∀ p : Perm (Fin 5), OMA.S_oeis_a186144.dist 5 p⁻¹ ≤ 11)
    (eq : ∀ p : Perm (Fin 5), OMA.S_oeis_a186144.dist 5 p⁻¹ = 11 ↔
      code5 p = 10342 ∨ code5 p = 1342) : a 5 = 2 := by
  let v : Perm (Fin 5) := swap 2 3 * swap 3 4
  let u : Perm (Fin 5) := swap 0 1 * v
  have hu : code5 u = 10342 := by rfl
  have hv : code5 v = 1342 := by rfl
  have ne : u⁻¹ ≠ v⁻¹ := by
    intro h
    have bad := congrArg code5 (inv_injective h)
    rw [hu, hv] at bad
    exact (by decide : (10342 : ℕ) ≠ 1342) bad
  have classify (p : Perm (Fin 5)) :
      OMA.S_oeis_a186144.dist 5 p⁻¹ = 11 ↔ p = u ∨ p = v := by
    rw [eq p, ← hu, ← hv, code5_injective.eq_iff, code5_injective.eq_iff]
  have hd : diam 5 = 11 := by
    unfold diam
    apply le_antisymm
    · apply Finset.sup_le
      intro σ _
      simpa only [inv_inv] using ub σ⁻¹
    · exact Finset.le_sup_of_le (Finset.mem_univ u⁻¹) ((classify u).mpr (Or.inl rfl)).ge
  unfold a
  refine Finset.card_eq_two.mpr ⟨u⁻¹, v⁻¹, ne, ?_⟩
  apply Finset.ext
  intro σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, hd]
  simpa only [inv_inv, inv_eq_iff_eq_inv] using classify σ⁻¹

end LX

-- Five
namespace LX
open Equiv OMA.S_oeis_a186144

theorem five : a 5 = 2 := by
  let s := fun p : Perm (Fin 5) => score5 (p 0).val (p 1).val (p 2).val (p 3).val
  have cert (p : Perm (Fin 5)) :
      (s p = 0 ↔ code5 p = 1234) ∧
      (code5 p ≠ 1234 → s p = min (s (p*t 5)) (s (p*finRotate 5)) + 1) ∧
      s p ≤ 11 ∧ (s p = 11 ↔ code5 p = 10342 ∨ code5 p = 1342) := by
    have sep (i j : Fin 5) (ne : i ≠ j) : (p i).val ≠ (p j).val :=
      fun eq => ne (p.injective (Fin.ext eq))
    exact five_table_spec (p 0).isLt (p 1).isLt (p 2).isLt (p 3).isLt (p 4).isLt
      (sep 0 1 (by decide)) (sep 0 2 (by decide)) (sep 1 2 (by decide))
      (sep 0 3 (by decide)) (sep 1 3 (by decide)) (sep 2 3 (by decide))
      (sep 0 4 (by decide)) (sep 1 4 (by decide)) (sep 2 4 (by decide)) (sep 3 4 (by decide))
  have eq := score_eq_dist s (fun p => (cert p).1.trans (code5_eq_1234 p))
    (fun p ne => (cert p).2.1 (fun k => ne ((code5_eq_1234 p).mp k)))
  exact five_card_count (fun p => (eq p).symm.trans_le (cert p).2.2.1)
    (fun p => by rw [← eq p]; exact (cert p).2.2.2)

end LX

-- Code
namespace LX
open Finset

/-- Target in the first period weakly after the start. -/
def liftY (n : ℕ) (q : ℕ → ℕ) (i : ℕ) : ℕ :=
  q i + if q i < i then n else 0

/-- Does the closest preceding copy of k invert with i? -/
def cInv (n : ℕ) (q : ℕ → ℕ) (k i : ℕ) : ℕ :=
  if liftY n q i + (if i < k then n else 0) < liftY n q k then 1 else 0

/-- Inversion count at one position in the cyclic lift. -/
def codeD (n : ℕ) (q : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ k ∈ range n, cInv n q k i

end LX

-- CodeRotate
namespace LX
open Finset

variable {n : ℕ} {q r : ℕ → ℕ}

/-- A simultaneous rotation of positions and labels preserves the lifted
target up to the change of origin and the wrap at the last position. -/
theorem liftY_rotate (hn : 2 ≤ n)
    (hq : ∀ i, i < n → q i < n) (hr : ∀ i, i < n → r i < n)
    (hrot : ∀ i, i < n → r i + 1 ≡ q ((i + 1) % n) [MOD n])
    {i : ℕ} (hi : i < n) :
    liftY n r i + 1 =
      liftY n q ((i + 1) % n) + (if i + 1 < n then 0 else n) := by
  have hri := hr i hi
  have hqi := hq ((i + 1) % n) (Nat.mod_lt _ (by omega))
  have hm : (r i + 1) % n = q ((i + 1) % n) % n := hrot i hi
  rw [Nat.mod_eq_of_lt hqi] at hm
  have hl : r i + 1 = q ((i + 1) % n) ∨
      (r i + 1 = n ∧ q ((i + 1) % n) = 0) := by
    by_cases h : r i + 1 < n
    · rw [Nat.mod_eq_of_lt h] at hm
      exact Or.inl hm
    · have he : r i + 1 = n := by omega
      rw [he, Nat.mod_self] at hm
      exact Or.inr ⟨he, hm.symm⟩
  have hp : (i + 1) % n = i + 1 ∨ (i + 1 = n ∧ (i + 1) % n = 0) := by
    by_cases h : i + 1 < n
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have he : i + 1 = n := by omega
      exact Or.inr ⟨he, by rw [he, Nat.mod_self]⟩
  have hb : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  unfold liftY
  split_ifs <;> omega

/-- Rotating both indices changes the period corrections in the inversion
test by precisely the two wrap corrections of the lifted targets. -/
theorem cInv_rotate (hn : 2 ≤ n)
    (hq : ∀ i, i < n → q i < n) (hr : ∀ i, i < n → r i < n)
    (hrot : ∀ i, i < n → r i + 1 ≡ q ((i + 1) % n) [MOD n])
    {k i : ℕ} (hk : k < n) (hi : i < n) :
    cInv n r k i = cInv n q ((k + 1) % n) ((i + 1) % n) := by
  have step (a : ℕ) (ha : a < n) :
      (a + 1) % n + (if a + 1 < n then 0 else n) = a + 1 := by
    by_cases h : a + 1 < n
    · rw [if_pos h, Nat.mod_eq_of_lt h, Nat.add_zero]
    · rw [if_neg h, show a + 1 = n by omega, Nat.mod_self, Nat.zero_add]
  have hc : (if i + 1 < n then 0 else n) + (if i < k then n else 0) =
      (if k + 1 < n then 0 else n) +
        (if (i + 1) % n < (k + 1) % n then n else 0) := by
    have si := step i hi
    have sk := step k hk
    split_ifs at si sk ⊢ <;> omega
  have yi := liftY_rotate hn hq hr hrot hi
  have yk := liftY_rotate hn hq hr hrot hk
  have hiff : liftY n r i + (if i < k then n else 0) < liftY n r k ↔
      liftY n q ((i + 1) % n) + (if (i + 1) % n < (k + 1) % n then n else 0) <
        liftY n q ((k + 1) % n) := by omega
  unfold cInv
  simp only [hiff]

/-- The inversion code rotates with the positions. -/
theorem codeD_rotate (hn : 2 ≤ n)
    (hq : ∀ i, i < n → q i < n) (hr : ∀ i, i < n → r i < n)
    (hrot : ∀ i, i < n → r i + 1 ≡ q ((i + 1) % n) [MOD n])
    {i : ℕ} (hi : i < n) :
    codeD n r i = codeD n q ((i + 1) % n) := by
  unfold codeD
  calc
    _ = ∑ k ∈ range n, cInv n q ((1 + k) % n) ((i + 1) % n) := by
      refine sum_congr rfl ?_
      intro k hk
      rw [Nat.add_comm 1 k]
      exact cInv_rotate hn hq hr hrot (mem_range.mp hk) hi
    _ = _ := sum_cyclic_range n 1 (fun k => cInv n q k ((i + 1) % n))

/-- The total lift is invariant under rotation. Equal label sums then give
equal numbers of backward arrows. -/
theorem backward_card_rotate (hn : 2 ≤ n)
    (hq : ∀ i, i < n → q i < n) (hr : ∀ i, i < n → r i < n)
    (hrot : ∀ i, i < n → r i + 1 ≡ q ((i + 1) % n) [MOD n])
    (hsum : (∑ i ∈ range n, r i) = ∑ i ∈ range n, q i) :
    ((range n).filter (fun i => r i < i)).card =
      ((range n).filter (fun i => q i < i)).card := by
  have hwrap : (∑ i ∈ range n, if i + 1 < n then 0 else n) = n := by
    have hlast : n - 1 ∈ range n := mem_range.mpr (by omega)
    have hz : ∀ i ∈ range n, i ≠ n - 1 → (if i + 1 < n then 0 else n) = 0 := by
      intro i hi hne
      have := mem_range.mp hi
      rw [if_pos (by omega)]
    rw [sum_eq_single_of_mem (n - 1) hlast hz, if_neg (by omega)]
  have htotal : (∑ i ∈ range n, liftY n r i) + n =
      (∑ i ∈ range n, liftY n q i) + n := by
    calc
      _ = ∑ i ∈ range n, (liftY n r i + 1) := by
        rw [sum_add_distrib, ← card_eq_sum_ones, card_range]
      _ = ∑ i ∈ range n, (liftY n q ((1 + i) % n) +
          (if i + 1 < n then 0 else n)) := by
        refine sum_congr rfl ?_
        intro i hi
        rw [Nat.add_comm 1 i]
        exact liftY_rotate hn hq hr hrot (mem_range.mp hi)
      _ = _ := by
        rw [sum_add_distrib, hwrap, sum_cyclic_range n 1 (liftY n q)]
  have expand (s : ℕ → ℕ) : (∑ i ∈ range n, liftY n s i) =
      (∑ i ∈ range n, s i) + ((range n).filter (fun i => s i < i)).card * n := by
    unfold liftY
    rw [sum_add_distrib, ← sum_filter (s := range n) (fun i => s i < i) (fun _ => n),
      sum_const]
    rfl
  have he := Nat.add_right_cancel htotal
  rw [expand r, expand q, hsum] at he
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (Nat.add_left_cancel he)

end LX

-- Turn
namespace LX
open Finset Equiv OMA.S_oeis_a186144

variable {n : ℕ}

/-- The scan code of a row at a given shift. -/
def digits (p : Perm (Fin n)) (g : ℕ) := codeD n (tab p g)

def mass (p : Perm (Fin n)) (g : ℕ) : ℕ := ∑ i ∈ range n, digits p g i

theorem rotate_index (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    split
    next h => rw [h, Fin.val_last, Nat.mod_self]
    next h =>
      have a : i.val ≠ m := fun e => h (Fin.ext e)
      exact (Nat.mod_eq_of_lt (by omega : i.val+1 < m+1)).symm

theorem turns_index (s : ℕ) (i : Fin n) :
    ((finRotate n ^ s) i).val = (i.val+s)%n := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ s ih =>
    rw [pow_succ', Perm.mul_apply, rotate_index, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem shifted_tab (p : Perm (Fin n)) (g s i : ℕ) (hi : i < n) :
    tab (p * finRotate n ^ s) (g+s*(n-1)) i + s ≡ tab p g ((i+s)%n) [MOD n] := by
  have hn : 0 < n := by omega
  have ha : g + s*(n-1) + s = g + s*n := by
    rw [Nat.add_assoc, ← Nat.mul_succ, show (n-1).succ = n by omega]
  have ix : (finRotate n ^ s) ⟨i,hi⟩ = (⟨(i+s)%n, Nat.mod_lt _ hn⟩ : Fin n) :=
    Fin.ext (turns_index s ⟨i,hi⟩)
  rw [tab_eq _ _ hi, tab_eq _ _ (Nat.mod_lt _ hn)]
  unfold q Nat.ModEq
  rw [Perm.mul_apply, ix, Nat.mod_add_mod, Nat.add_assoc, ha, ← Nat.add_assoc,
    Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem turn_info (hn : 2 ≤ n) (p : Perm (Fin n)) (g : ℕ) :
    H (p * finRotate n) (g+(n-1)) = H p g ∧
    (∀ i, i < n → digits (p * finRotate n) (g+(n-1)) i = digits p g ((i+1)%n)) ∧
    mass (p * finRotate n) (g+(n-1)) = mass p g := by
  let r := p * finRotate n
  let a := g+(n-1)
  have rt (i : ℕ) (hi : i < n) : tab r a i + 1 ≡ tab p g ((i+1)%n) [MOD n] := by
    simpa only [pow_one, one_mul] using shifted_tab p g 1 i hi
  have sum (p : Perm (Fin n)) (g : ℕ) : (∑ i ∈ range n, tab p g i) = ∑ i ∈ range n, i :=
    range_perm_sum _ (tab_bounded p g) (tab_inj p g) (fun i => i)
  have eq (i : ℕ) (hi : i < n) : digits r a i = digits p g ((i+1)%n) :=
    codeD_rotate hn (tab_bounded p g) (tab_bounded r a) rt hi
  refine ⟨?_, eq, ?_⟩
  · rw [tab_height, tab_height]
    exact backward_card_rotate hn (tab_bounded p g) (tab_bounded r a) rt
      ((sum r a).trans (sum p g).symm)
  unfold mass
  rw [← sum_cyclic_range n 1 (digits p g)]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_comm 1]
  exact eq i (mem_range.mp hi)

end LX

-- CodeEnd
namespace LX
open Finset

/-- When the cyclic inversion code vanishes, the lifted targets form a
translation. Each backward position contributes one period to their sum. -/
theorem codeD_end {n : ℕ} (q : ℕ → ℕ) (hn : 2 ≤ n)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (zero : ∀ i, i < n → codeD n q i = 0) :
    ∀ i, i < n → liftY n q i = i + ((range n).filter fun i => q i < i).card := by
  have ordered (k i : ℕ) (hk : k < n) (hi : i < n) (ne : k ≠ i) :
      liftY n q k < liftY n q i + (if i < k then n else 0) := by
    have term : cInv n q k i ≤ codeD n q i :=
      single_le_sum (f := fun j => cInv n q j i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
    rw [zero i hi, cInv] at term
    apply lt_of_le_of_ne
    · by_contra h
      rw [if_pos (lt_of_not_ge h)] at term
      omega
    · have qne : q k ≠ q i := fun e => ne (inj k i hk hi e)
      have qk := bounded k hk
      have qi := bounded i hi
      unfold liftY
      split_ifs <;> omega
  -- The displacement cannot decrease along any segment of the period.
  have gap (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
      liftY n q i + j ≤ liftY n q j + i := by
    induction j with
    | zero =>
      have e : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j ih =>
      by_cases h : i ≤ j
      · have prev := ih h (by omega)
        have step := ordered j (j + 1) (by omega) hj (by omega)
        rw [if_neg (show ¬ j + 1 < j by omega)] at step
        omega
      · have e : i = j + 1 := by omega
        subst i
        exact le_rfl
  -- The last-to-first comparison forces both inequalities to be tight.
  have wrap := ordered (n - 1) 0 (by omega) (by omega) (by omega)
  rw [if_pos (show 0 < n - 1 by omega)] at wrap
  have shift (i : ℕ) (hi : i < n) : liftY n q i = i + liftY n q 0 := by
    have lower := gap 0 i (Nat.zero_le i) hi
    have upper := gap i (n - 1) (by omega) (by omega)
    omega
  have labels : (∑ i ∈ range n, q i) = ∑ i ∈ range n, i :=
    range_perm_sum q bounded inj (fun i => i)
  have total : (∑ i ∈ range n, (q i + if q i < i then n else 0)) =
      ∑ i ∈ range n, (i + liftY n q 0) :=
    sum_congr rfl fun i hi => shift i (mem_range.mp hi)
  rw [sum_add_distrib, sum_add_distrib, labels,
    ← sum_filter (s := range n) (fun i => q i < i) (fun _ => n),
    sum_const, sum_const, card_range] at total
  have offset : n * liftY n q 0 = ((range n).filter fun i => q i < i).card * n :=
    (Nat.add_left_cancel total).symm
  rw [Nat.mul_comm _ n] at offset
  intro i hi
  exact (shift i hi).trans (congrArg (i + ·)
    (Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) offset))

end LX

-- Sort
namespace LX
open Finset Equiv OMA.S_oeis_a186144

variable {n : ℕ}

/-- Certificate of a directed sorting word with specified length. -/
def sorts (p : Perm (Fin n)) (m : ℕ) : Prop :=
  ∃ l : List (Perm (Fin n)), (∀ u ∈ l, u = t n ∨ u = finRotate n) ∧
    p * l.prod = 1 ∧ l.length = m

theorem sorts_prefix (p v : Perm (Fin n)) {m : ℕ} (l : List (Perm (Fin n)))
    (hl : ∀ u ∈ l, u = t n ∨ u = finRotate n) (he : p * l.prod = v)
    (s : sorts v m) : sorts p (l.length + m) := by
  obtain ⟨r,hr,eq,len⟩ := s
  refine ⟨l ++ r, ?_, ?_, by simp [len]⟩
  · intro u hu
    rcases List.mem_append.mp hu with e | e
    · exact hl u e
    · exact hr u e
  rw [List.prod_append, ← mul_assoc, he, eq]

theorem sorts_turns (p : Perm (Fin n)) (a m : ℕ)
    (s : sorts (p * finRotate n ^ a) m) : sorts p (a + m) := by
  have hl : ∀ u ∈ List.replicate a (finRotate n), u = t n ∨ u = finRotate n :=
    fun _ h => Or.inr (List.mem_replicate.mp h).2
  simpa only [List.length_replicate] using
    sorts_prefix p _ _ hl (by rw [List.prod_replicate]) s

theorem sorts_dist (p : Perm (Fin n)) {m : ℕ} (s : sorts p m) :
    OMA.S_oeis_a186144.dist n p⁻¹ ≤ m ∧
    ∃ w : List (Perm (Fin n)), (∀ u ∈ w, u = t n ∨ u = finRotate n) ∧
      w.prod = p⁻¹ ∧ w.length = OMA.S_oeis_a186144.dist n p⁻¹ := by
  obtain ⟨l, hl, eq, len⟩ := s
  have pr : l.prod = p⁻¹ := by
    apply mul_left_cancel (a := p)
    rw [eq, mul_inv_cancel]
  let W := {k : ℕ | ∃ r : List (Perm (Fin n)), r.length = k ∧
    (∀ u ∈ r, u = t n ∨ u = finRotate n) ∧ r.prod = p⁻¹}
  have hw : m ∈ W := ⟨l,len,hl,pr⟩
  refine ⟨Nat.sInf_le hw, ?_⟩
  obtain ⟨w,he,hv,hp⟩ := Nat.sInf_mem (show W.Nonempty from ⟨m,hw⟩)
  exact ⟨w,hv,hp,he⟩

theorem turns_info (hn : 2 ≤ n) (p : Perm (Fin n)) (g a : ℕ) :
    H (p * finRotate n ^ a) (g+a*(n-1)) = H p g ∧
    (∀ i, i < n → digits (p * finRotate n ^ a) (g+a*(n-1)) i = digits p g ((i+a)%n)) ∧
    mass (p * finRotate n ^ a) (g+a*(n-1)) = mass p g := by
  induction a with
  | zero =>
    simp only [pow_zero, mul_one, zero_mul, add_zero]
    exact ⟨trivial,fun i hi => by rw [Nat.mod_eq_of_lt hi], trivial⟩
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
    obtain ⟨h,d,w⟩ := turn_info hn (p * finRotate n ^ a) (g+a*(n-1))
    refine ⟨h.trans ih.1, ?_, w.trans ih.2.2⟩
    intro i hi
    rw [d i hi, ih.2.1 _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
      show i+1+a=i+a.succ by omega]

/-- If a rotation deadline is compatible with the shift, rotating
the prescribed number of times finishes a row with no inversions. -/
theorem sorts_terminal (hn : 2 ≤ n) (p : Perm (Fin n)) (g s : ℕ)
    (align : H p g + s ≡ g [MOD n]) (zero : mass p g = 0) : sorts p s := by
  have z (i : ℕ) (hi : i < n) : digits p g i = 0 := by
    have le : digits p g i ≤ mass p g :=
      single_le_sum (f := digits p g) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  have y := codeD_end _ hn (tab_bounded p g) (tab_inj p g) z
  rw [← tab_height] at y
  have eq : p * finRotate n ^ s = 1 := by
    apply Equiv.ext
    intro i
    let j := (finRotate n ^ s) i
    have h : (p j).val + g ≡ j.val + H p g [MOD n] := by
      rw [← y _ j.isLt]
      unfold liftY
      rw [tab_eq p g j.isLt]
      unfold q Nat.ModEq
      split_ifs <;> simp
    have e : j.val + H p g ≡ i.val + g [MOD n] := by
      have ti : j.val = (i.val+s)%n := turns_index s i
      have ha := align.add_left i.val
      unfold Nat.ModEq at *
      rw [ti, Nat.mod_add_mod, show i.val+s+H p g=i.val+(H p g+s) by omega]
      exact ha
    exact Fin.ext ((Nat.ModEq.add_right_cancel' g (h.trans e)).eq_of_lt_of_lt (p j).isLt i.isLt)
  simpa only [Nat.add_zero] using sorts_turns p s 0
    ⟨[], by simp, by simpa using eq, rfl⟩

end LX

-- CodeSwap
namespace LX

open Finset

variable {n : ℕ}

/-- Separate the contributions of the first two positions. -/
theorem codeD_pair (q : ℕ → ℕ) (hn : 2 ≤ n) (i : ℕ) :
    codeD n q i =
      (∑ k ∈ range (n - 2), cInv n q (k + 2) i) + cInv n q 1 i + cInv n q 0 i := by
  calc
    _ = ∑ k ∈ range (n - 2 + 1 + 1), cInv n q k i := by
      unfold codeD
      rw [show n - 2 + 1 + 1 = n by omega]
    _ = _ := by rw [sum_range_succ', sum_range_succ']

/-- A larger code at position one detects a descent in the lifted targets. -/
theorem codeD_zero_lt_one_iff (q : ℕ → ℕ) (hn : 2 ≤ n)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j) :
    codeD n q 0 < codeD n q 1 ↔ liftY n q 1 < liftY n q 0 := by
  have h0 := bounded 0 (by omega)
  have hy0 : liftY n q 0 = q 0 := by simp [liftY]
  have hne : liftY n q 0 ≠ liftY n q 1 := by
    have hq : q 0 ≠ q 1 := fun h => Nat.zero_ne_one (inj 0 1 (by omega) (by omega) h)
    rw [hy0]
    unfold liftY
    split_ifs <;> omega
  -- Every later position contributes with the same period shift at both ends.
  have mono (i j : ℕ) (hi : i < 2) (hj : j < 2)
      (hij : liftY n q i < liftY n q j) (m : ℕ) :
      (∑ k ∈ range m, cInv n q (k + 2) j) ≤
        ∑ k ∈ range m, cInv n q (k + 2) i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      refine Nat.add_le_add ih ?_
      unfold cInv
      split_ifs <;> omega
  have h00 : cInv n q 0 0 = 0 := by simp [cInv]
  have h11 : cInv n q 1 1 = 0 := by simp [cInv]
  rw [codeD_pair q hn 0, codeD_pair q hn 1, h00, h11]
  rcases lt_or_gt_of_ne hne with h | h
  · have hsum := mono 0 1 (by decide) (by decide) h (n - 2)
    have h01 : cInv n q 0 1 = 0 := by unfold cInv; split_ifs <;> omega
    omega
  · have hsum := mono 1 0 (by decide) (by decide) h (n - 2)
    have h01 : cInv n q 0 1 = 1 := by unfold cInv; split_ifs <;> omega
    have h10 : cInv n q 1 0 = 0 := by unfold cInv; split_ifs <;> omega
    omega

/-- In a lifted descent at the start neither target wraps around the period. -/
theorem liftY_first_descent (q : ℕ → ℕ) (hn : 2 ≤ n)
    (bounded : ∀ i, i < n → q i < n)
    (hinv : liftY n q 1 < liftY n q 0) :
    0 < q 1 ∧ q 1 < q 0 := by
  have h0 := bounded 0 (by omega)
  unfold liftY at hinv
  split_ifs at hinv <;> omega

/-- Swapping a descent at the start removes its one mutual inversion.
The other contributions follow the targets under the swap. -/
theorem codeD_swap (q r : ℕ → ℕ) (hn : 2 ≤ n)
    (bounded : ∀ i, i < n → q i < n)
    (hinv : liftY n q 1 < liftY n q 0)
    (hr0 : r 0 = q 1) (hr1 : r 1 = q 0)
    (ht : ∀ i, 2 ≤ i → i < n → r i = q i) :
    codeD n r 0 + 1 = codeD n q 1 ∧ codeD n r 1 = codeD n q 0 ∧
      ∀ i, 2 ≤ i → i < n → codeD n r i = codeD n q i := by
  obtain ⟨hp, hlt⟩ := liftY_first_descent q hn bounded hinv
  have h0 : liftY n q 0 < n := by simpa [liftY] using bounded 0 (by omega)
  have y0 : liftY n r 0 = liftY n q 1 := by
    unfold liftY
    rw [hr0]
    split_ifs <;> omega
  have y1 : liftY n r 1 = liftY n q 0 := by
    unfold liftY
    rw [hr1]
    split_ifs <;> omega
  have yt (i : ℕ) (hi : 2 ≤ i) (hin : i < n) : liftY n r i = liftY n q i := by
    simp only [liftY, ht i hi hin]
  have tail (i j : ℕ) (he : liftY n r i = liftY n q j)
      (hs : ∀ k : ℕ, 2 ≤ k → (i < k ↔ j < k)) :
      (∑ k ∈ range (n - 2), cInv n r (k + 2) i) =
        ∑ k ∈ range (n - 2), cInv n q (k + 2) j := by
    refine sum_congr rfl ?_
    intro k hk
    have hk' := mem_range.mp hk
    simp only [cInv, he, yt (k + 2) (by omega) (by omega), hs (k + 2) (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · have r00 : cInv n r 0 0 = 0 := by simp [cInv]
    have r10 : cInv n r 1 0 = 0 := by unfold cInv; split_ifs <;> omega
    have q11 : cInv n q 1 1 = 0 := by simp [cInv]
    have q01 : cInv n q 0 1 = 1 := by unfold cInv; split_ifs <;> omega
    rw [codeD_pair r hn 0, codeD_pair q hn 1, tail 0 1 y0 (by intros; omega),
      r00, r10, q11, q01] <;> omega
  · have r11 : cInv n r 1 1 = 0 := by simp [cInv]
    have r01 : cInv n r 0 1 = 0 := by unfold cInv; split_ifs <;> omega
    have q00 : cInv n q 0 0 = 0 := by simp [cInv]
    have q10 : cInv n q 1 0 = 0 := by unfold cInv; split_ifs <;> omega
    rw [codeD_pair r hn 1, codeD_pair q hn 0, tail 1 0 y1 (by intros; omega),
      r11, r01, q00, q10]
  · intro i hi hin
    have yi := yt i hi hin
    have e0 : cInv n r 0 i = cInv n q 1 i := by
      simp only [cInv, yi, y0, show ¬ i < 0 by omega, show ¬ i < 1 by omega, if_false]
    have e1 : cInv n r 1 i = cInv n q 0 i := by
      simp only [cInv, yi, y1, show ¬ i < 0 by omega, show ¬ i < 1 by omega, if_false]
    rw [codeD_pair r hn i, codeD_pair q hn i, tail i i yi (by intros; rfl), e0, e1]
    omega

/-- The backward positions themselves are unchanged by the initial descent swap. -/
theorem backward_card_swap (q r : ℕ → ℕ) (hn : 2 ≤ n)
    (bounded : ∀ i, i < n → q i < n)
    (hinv : liftY n q 1 < liftY n q 0)
    (hr0 : r 0 = q 1) (hr1 : r 1 = q 0)
    (ht : ∀ i, 2 ≤ i → i < n → r i = q i) :
    ((range n).filter (fun i => r i < i)).card =
      ((range n).filter (fun i => q i < i)).card := by
  obtain ⟨hp, hlt⟩ := liftY_first_descent q hn bounded hinv
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  by_cases hin : i < n
  · by_cases hi : 2 ≤ i
    · rw [ht i hi hin]
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega
  · omega

end LX

-- Pass
namespace LX

/-- Slot zero carries the smaller entry to the next comparison. -/
def stepD (n : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then min (d 0) (d 1)
  else if i + 1 < n then d (i + 1)
  else if d 0 < d 1 then d 1 - 1 else d 0

def afterD (n : ℕ) (d : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => d
  | k + 1 => stepD n (afterD n d k)

theorem afterD_add (n : ℕ) (d : ℕ → ℕ) (a b : ℕ) :
    afterD n d (a + b) = afterD n (afterD n d a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (stepD n) ih

variable {n h k g : ℕ} {d : ℕ → ℕ}

/-- The carrier bounds the scanned prefix from below. The unread slots
still contain the original suffix, and every emitted value is below h. -/
theorem afterD_partial (hn : 2 ≤ n) (bound : ∀ i < n, d i ≤ h)
    (start : d 0 < h) (hk : k ≤ n - 1) :
    (∀ i ≤ k, afterD n d k 0 ≤ d i) ∧
    afterD n d k 0 < h ∧
    (∀ j, 0 < j → j + k < n → afterD n d k j = d (j + k)) ∧
    (∀ j < n, n ≤ j + k → afterD n d k j < h) := by
  induction k with
  | zero =>
    refine ⟨?_, start, ?_, ?_⟩
    · intro i hi
      have e : i = 0 := by omega
      subst i
      exact Nat.le_refl _
    · intro j _ _
      rfl
    · intro j hj hjk
      omega
  | succ k ih =>
    obtain ⟨scanned, carry, unread, emitted⟩ := ih (by omega)
    have headEq : afterD n d k 1 = d (k + 1) := by
      rw [unread 1 (by omega) (by omega), Nat.add_comm 1 k]
    have left : afterD n d (k + 1) 0 ≤ afterD n d k 0 :=
      Nat.min_le_left (afterD n d k 0) (afterD n d k 1)
    have right : afterD n d (k + 1) 0 ≤ afterD n d k 1 :=
      Nat.min_le_right (afterD n d k 0) (afterD n d k 1)
    refine ⟨?_, Nat.lt_of_le_of_lt left carry, ?_, ?_⟩
    · intro i hi
      by_cases earlier : i ≤ k
      · exact Nat.le_trans left (scanned i earlier)
      · have e : i = k + 1 := by omega
        rw [e, ← headEq]
        exact right
    · intro j hj hjk
      change stepD n (afterD n d k) j = d (j + (k + 1))
      rw [stepD, if_neg (show j ≠ 0 by omega), if_pos (show j + 1 < n by omega),
        unread (j + 1) (by omega) (by omega), show j + 1 + k = j + (k + 1) by omega]
    · intro j hj hjk
      change stepD n (afterD n d k) j < h
      rw [stepD, if_neg (show j ≠ 0 by omega)]
      by_cases mid : j + 1 < n
      · rw [if_pos mid]
        exact emitted (j + 1) mid (by omega)
      · rw [if_neg mid, headEq]
        have top := bound (k + 1) (by omega)
        split <;> omega

/-- A complete pass strictly lowers the bound and carries a zero to the front. -/
theorem afterD_full (hn : 2 ≤ n) (bound : ∀ i < n, d i ≤ h)
    (start : d 0 < h) (zero : ∃ i < n, d i = 0) :
    (∀ i < n, afterD n d (n - 1) i < h) ∧ afterD n d (n - 1) 0 = 0 := by
  obtain ⟨scanned, carry, _, emitted⟩ := afterD_partial hn bound start (Nat.le_refl (n - 1))
  constructor
  · intro i hi
    by_cases e : i = 0
    · subst i
      exact carry
    · exact emitted i hi (by omega)
  · obtain ⟨i, hi, zi⟩ := zero
    have le := scanned i (by omega)
    omega

theorem afterD_zero (hn : 2 ≤ n) (hh : 0 < h) (bound : ∀ i < n, d i ≤ h)
    (start : d 0 < h) (zero : ∃ i < n, d i = 0) :
    ∀ i < n, afterD n d (h * (n - 1)) i = 0 := by
  induction h generalizing d with
  | zero => omega
  | succ h ih =>
    obtain ⟨smaller, front⟩ := afterD_full hn bound start zero
    rw [Nat.succ_mul, Nat.add_comm (h * (n - 1)), afterD_add]
    by_cases pos : 0 < h
    · exact ih (d := afterD n d (n - 1)) pos (fun i hi => Nat.le_of_lt_succ (smaller i hi))
        (by omega) ⟨0, by omega, front⟩
    · have e : h = 0 := by omega
      subst h
      rw [Nat.zero_mul]
      intro i hi
      change afterD n d (n - 1) i = 0
      have le := smaller i hi
      omega

/-- A short initial pass suffices when it sees every entry at height h
and also an entry strictly below h - 1. -/
theorem afterD_zero_early (hn : 2 ≤ n) (hh : 2 ≤ h) (hg : 0 < g) (gn : g < n)
    (bound : ∀ i < n, d i ≤ h) (start : d 0 < h)
    (tail : ∀ i, g < i → i < n → d i < h)
    (low : ∃ i ≤ g, d i + 1 < h) (zero : ∃ i < n, d i = 0) :
    ∀ i < n, afterD n d (g + (h - 1) * (n - 1)) i = 0 := by
  obtain ⟨scanned, carry, unread, emitted⟩ :=
    afterD_partial hn bound start (show g ≤ n - 1 by omega)
  rw [afterD_add]
  refine afterD_zero (h := h - 1) (d := afterD n d g) hn (by omega) ?_ ?_ ?_
  · intro j hj
    by_cases e : j = 0
    · subst j
      omega
    by_cases fresh : j + g < n
    · rw [unread j (by omega) fresh]
      have lt := tail (j + g) (by omega) fresh
      omega
    · have lt := emitted j hj (by omega)
      omega
  · obtain ⟨i, hi, small⟩ := low
    have le := scanned i hi
    omega
  · obtain ⟨i, hi, zi⟩ := zero
    by_cases seen : i ≤ g
    · have le := scanned i seen
      exact ⟨0, Nat.lt_trans hg gn, by omega⟩
    · refine ⟨i - g, by omega, ?_⟩
      rw [unread (i - g) (by omega) (by omega), show i - g + g = i by omega, zi]

end LX

-- Compare
namespace LX
open Equiv Finset OMA.S_oeis_a186144

variable {n : ℕ}

theorem scan_mass_pair (hn : 2 ≤ n) (p : Perm (Fin n)) (g : ℕ) :
    mass p g = (∑ k ∈ range (n - 2), digits p g (k + 2)) +
      digits p g 1 + digits p g 0 := by
  calc
    _ = ∑ k ∈ range (n - 2 + 1 + 1), digits p g k := by
      unfold mass
      rw [show n - 2 + 1 + 1 = n by omega]
    _ = _ := by rw [sum_range_succ', sum_range_succ']

/-- A comparison requiring a transposition pays for it with one unit of mass. -/
theorem scan_swap_info (hn : 2 ≤ n) (p : Perm (Fin n)) (g : ℕ)
    (hlt : digits p g 0 < digits p g 1) :
    H (p * t n) g = H p g ∧ 1 + mass (p * t n) g = mass p g ∧
    digits (p * t n) g 0 + 1 = digits p g 1 ∧
    digits (p * t n) g 1 = digits p g 0 ∧
    ∀ i, 2 ≤ i → i < n → digits (p * t n) g i = digits p g i := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have hr0 : tab (p * t n) g 0 = tab p g 1 := by
    rw [tab_eq _ _ h0, tab_eq _ _ h1]
    unfold q
    rw [Perm.mul_apply, t, dif_pos hn, Equiv.swap_apply_left]
  have hr1 : tab (p * t n) g 1 = tab p g 0 := by
    rw [tab_eq _ _ h1, tab_eq _ _ h0]
    unfold q
    rw [Perm.mul_apply, t, dif_pos hn, Equiv.swap_apply_right]
  have ht (i : ℕ) (hi : 2 ≤ i) (hin : i < n) : tab (p * t n) g i = tab p g i := by
    have ne0 : (⟨i, hin⟩ : Fin n) ≠ ⟨0, h0⟩ := fun e =>
      (show i ≠ 0 by omega) (congrArg Fin.val e)
    have ne1 : (⟨i, hin⟩ : Fin n) ≠ ⟨1, h1⟩ := fun e =>
      (show i ≠ 1 by omega) (congrArg Fin.val e)
    rw [tab_eq _ _ hin, tab_eq _ _ hin]
    unfold q
    rw [Perm.mul_apply, t, dif_pos hn, Equiv.swap_apply_of_ne_of_ne ne0 ne1]
  have hinv := (codeD_zero_lt_one_iff _ hn (tab_bounded p g) (tab_inj p g)).mp hlt
  have hd : digits (p * t n) g 0 + 1 = digits p g 1 ∧
      digits (p * t n) g 1 = digits p g 0 ∧
      ∀ i, 2 ≤ i → i < n → digits (p * t n) g i = digits p g i :=
    codeD_swap _ _ hn (tab_bounded p g) hinv hr0 hr1 ht
  refine ⟨?_, ?_, hd⟩
  · rw [tab_height, tab_height]
    exact backward_card_swap _ _ hn (tab_bounded p g) hinv hr0 hr1 ht
  · obtain ⟨d0, d1, dt⟩ := hd
    have tails : (∑ k ∈ range (n - 2), digits (p * t n) g (k + 2)) =
        ∑ k ∈ range (n - 2), digits p g (k + 2) := by
      refine sum_congr rfl ?_
      intro k hk
      have hk' := mem_range.mp hk
      exact dt (k + 2) (by omega) (by omega)
    rw [scan_mass_pair hn, scan_mass_pair hn p, tails, d1]
    omega

/-- Compare the first two slots, leaving the following rotation to the caller. -/
theorem scan_compare (hn : 2 ≤ n) (p : Perm (Fin n)) (g : ℕ) :
    ∃ (l : List (Perm (Fin n))) (v : Perm (Fin n)),
      (∀ u ∈ l, u = t n ∨ u = finRotate n) ∧ p * l.prod = v ∧
      H v g = H p g ∧ l.length + mass v g = mass p g ∧
      (∀ i, i < n → digits (v * finRotate n) (g + (n - 1)) i = stepD n (digits p g) i) := by
  have turn (v : Perm (Fin n))
      (front : digits v g 1 = min (digits p g 0) (digits p g 1))
      (back : digits v g 0 =
        if digits p g 0 < digits p g 1 then digits p g 1 - 1 else digits p g 0)
      (tail : ∀ i, 2 ≤ i → i < n → digits v g i = digits p g i)
      (i : ℕ) (hi : i < n) :
      digits (v * finRotate n) (g + (n - 1)) i = stepD n (digits p g) i := by
    rw [(turn_info hn v g).2.1 i hi, stepD]
    by_cases h : i = 0
    · rw [if_pos h, h, Nat.mod_eq_of_lt (show 0 + 1 < n by omega)]
      exact front
    rw [if_neg h]
    by_cases mid : i + 1 < n
    · rw [if_pos mid, Nat.mod_eq_of_lt mid]
      exact tail (i + 1) (by omega) mid
    · rw [if_neg mid, show i + 1 = n by omega, Nat.mod_self]
      exact back
  by_cases h : digits p g 0 < digits p g 1
  · obtain ⟨height, cost, d0, d1, dt⟩ := scan_swap_info hn p g h
    refine ⟨[t n], p * t n, by simp, by simp, height, cost, turn _ ?_ ?_ dt⟩
    · rw [min_eq_left h.le, d1]
    · rw [if_pos h]
      omega
  · refine ⟨[], p, by simp, by simp, rfl, by simp, turn p ?_ ?_ (by intros; rfl)⟩
    · rw [min_eq_right (Nat.le_of_not_gt h)]
    · rw [if_neg h]

end LX

-- ScanRun
namespace LX
open Finset Equiv OMA.S_oeis_a186144

variable {n : ℕ}

theorem afterD_congr (hn : 2 ≤ n) {d e : ℕ → ℕ} (he : ∀ i, i < n → d i = e i)
    (a : ℕ) : ∀ i, i < n → afterD n d a i = afterD n e a i := by
  induction a with
  | zero => exact he
  | succ a ih =>
    intro i hi
    rw [afterD, afterD, stepD, stepD, ih 0 (by omega), ih 1 (by omega)]
    by_cases lt : i+1 < n
    · rw [ih (i+1) lt]
    · rw [if_neg lt, if_neg lt]

theorem scan_run (hn : 2 ≤ n) (p : Perm (Fin n)) (g s a : ℕ)
    (deadline : a ≤ s + 1) (align : H p g + s ≡ g [MOD n])
    (zero : ∀ i, i < n → afterD n (digits p g) a i = 0) :
    sorts p (s + mass p g) := by
  induction a generalizing p g s with
  | zero =>
    have z : mass p g = 0 := sum_eq_zero fun i hi => zero i (mem_range.mp hi)
    rw [z, add_zero]
    exact sorts_terminal hn p g s align z
  | succ a ih =>
    obtain ⟨l,v,valid,pv,hv,cost,cmp⟩ := scan_compare hn p g
    let r := v * finRotate n
    let b := g + (n-1)
    obtain ⟨hr,_,wr⟩ := turn_info hn v g
    have z (i : ℕ) (hi : i < n) : afterD n (digits r b) a i = 0 := by
      rw [afterD_congr hn cmp a i hi]
      have eq := zero i hi
      rw [show a+1=1+a by omega, afterD_add] at eq
      exact eq
    by_cases es : s = 0
    · subst s
      have ea : a = 0 := by omega
      subst a
      have m : mass r b = 0 := sum_eq_zero fun i hi => z i (mem_range.mp hi)
      have mv : mass v g = 0 := wr.symm.trans m
      have cert := sorts_prefix p v l valid pv (sorts_terminal hn v g 0 (by rw [hv]; exact align) mv)
      rwa [show 0 + mass p g = l.length + 0 by omega]
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero es
    subst s
    have al : H r b + u ≡ b [MOD n] := by
      apply Nat.ModEq.add_right_cancel' 1
      change H (v * finRotate n) (g + (n-1)) + u + 1 ≡ g + (n-1) + 1 [MOD n]
      rw [hr,hv,Nat.add_assoc,Nat.add_assoc g, Nat.sub_add_cancel (show 1 ≤ n by omega)]
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
      exact align
    have c := ih r b u (by omega) al z
    have c' : sorts v (1 + (u + mass v g)) := by
      have eq : mass r b = mass v g := wr
      rw [eq] at c
      apply sorts_turns
      rw [pow_one]
      exact c
    rw [show u.succ + mass p g = l.length + (1 + (u + mass v g)) by omega]
    exact sorts_prefix p v l valid pv c'

end LX

-- CodeBound
namespace LX
open Finset

variable {n : ℕ}

/-- Count an incoming inversion, a label no larger than the position,
and the missing inversion at the position itself if it moves. -/
def quota (n : ℕ) (q : ℕ → ℕ) (i k : ℕ) : ℕ :=
  cInv n q k i + (if q k ≤ i then 1 else 0) + (if k = i ∧ q i ≠ i then 1 else 0)

def budgetD (q : ℕ → ℕ) (i k : ℕ) : ℕ :=
  (if q k < k then 1 else 0) + (if k ≤ i then 1 else 0)

theorem quota_le (q : ℕ → ℕ) (bounded : ∀ i, i < n → q i < n)
    {i k : ℕ} (hi : i < n) (hk : k < n) : quota n q i k ≤ budgetD q i k := by
  have qi := bounded i hi
  have qk := bounded k hk
  by_cases e : k = i
  · subst k
    simp only [quota, budgetD, cInv, Nat.lt_irrefl, if_false, Nat.add_zero, true_and,
      Nat.le_refl, if_true]
    split_ifs <;> omega
  simp only [quota, budgetD, cInv, liftY, e, false_and, if_false, Nat.add_zero]
  split_ifs <;> omega

theorem quota_sum (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j) {i : ℕ} (hi : i < n) :
    (∑ k ∈ range n, quota n q i k) =
      codeD n q i + (∑ k ∈ range n, if k ≤ i then 1 else 0) + (if q i ≠ i then 1 else 0) := by
  have u := range_perm_sum q bounded inj (fun j => if j ≤ i then 1 else 0)
  have w : (∑ k ∈ range n, if k = i ∧ q i ≠ i then 1 else 0) =
      (if q i ≠ i then 1 else 0) := by
    by_cases hm : q i ≠ i
    · simp [hm,hi]
    · simp [hm]
  simp only [quota, codeD, sum_add_distrib, u, w]

theorem budgetD_sum (n : ℕ) (q : ℕ → ℕ) (i : ℕ) :
    (∑ k ∈ range n, budgetD q i k) =
      ((range n).filter fun k => q k < k).card + (∑ k ∈ range n, if k ≤ i then 1 else 0) := by
  simp only [budgetD, sum_add_distrib]
  rw [← sum_filter (s := range n) (fun k => q k < k) (fun _ => (1 : ℕ)),
    ← card_eq_sum_ones]

theorem codeD_bound (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j) {i : ℕ} (hi : i < n) :
    codeD n q i + (if q i ≠ i then 1 else 0) ≤ ((range n).filter fun k => q k < k).card := by
  have b : (∑ k ∈ range n, quota n q i k) ≤ ∑ k ∈ range n, budgetD q i k :=
    sum_le_sum fun _ h => quota_le q bounded hi (mem_range.mp h)
  rw [quota_sum q bounded inj hi, budgetD_sum] at b
  omega

theorem codeD_zero_exists (n : ℕ) (hn : 0 < n) (q : ℕ → ℕ) :
    ∃ i < n, codeD n q i = 0 := by
  obtain ⟨i, hi, best⟩ := exists_max_image (range n) (liftY n q) ⟨0, mem_range.mpr hn⟩
  refine ⟨i, mem_range.mp hi, sum_eq_zero ?_⟩
  intro k hk
  have le := best k hk
  unfold cInv
  rw [if_neg (by omega)]

end LX

-- Routes
namespace LX
open Finset Equiv OMA.S_oeis_a186144

variable {n : ℕ}

theorem digit_le (p : Perm (Fin n)) (g i : ℕ) (hi : i < n) :
    digits p g i + (if tab p g i ≠ i then 1 else 0) ≤ H p g := by
  rw [tab_height]
  exact codeD_bound _ (tab_bounded p g) (tab_inj p g) hi

theorem flat_sorts (hn : 2 ≤ n) (p : Perm (Fin n)) (g : ℕ) (flat : H p g = 0) :
    sorts p g ∧ mass p g = 0 := by
  have z : mass p g = 0 := by
    apply sum_eq_zero
    intro i hi
    have u := digit_le p g i (mem_range.mp hi)
    omega
  exact ⟨sorts_terminal hn p g g (by rw [flat, zero_add]) z, z⟩

/-- Rotate to a moved position, then scan for at most h passes.
The last comparison need not be followed by a rotation. -/
theorem sorts_from (hn : 2 ≤ n) (p : Perm (Fin n)) (g i s : ℕ)
    (hi : i < n) (moved : tab p g i ≠ i)
    (al : H p g + s ≡ g [MOD n])
    (deadline : i + H p g * (n - 1) ≤ s + 1) :
    sorts p (s + mass p g) := by
  let v := p * finRotate n ^ i
  let b := g+i*(n-1)
  obtain ⟨hv, eq, mv⟩ := turns_info hn p g i
  have u := digit_le p g i hi
  rw [if_pos moved] at u
  have start : digits v b 0 < H p g := by
    rw [eq 0 (by omega), zero_add, Nat.mod_eq_of_lt hi]
    omega
  have ht : H v b = H p g := hv
  have bound (j : ℕ) (hj : j < n) : digits v b j ≤ H p g := by
    have le := digit_le v b j hj
    omega
  have z := afterD_zero hn (show 0 < H p g by omega) bound start
    (codeD_zero_exists n (by omega) (tab v b))
  have cost : i ≤ s := by
    have pos : 0 < H p g * (n - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have align : H v b + (s-i) ≡ b [MOD n] := by
    apply Nat.ModEq.add_right_cancel' i
    rw [ht, Nat.add_assoc, Nat.sub_add_cancel cost]
    have be : b + i = g + i*n := by
      unfold b
      rw [Nat.add_assoc, ← Nat.mul_succ, show (n-1).succ = n by omega]
    rw [be]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
    exact al
  have w := scan_run hn v b (s-i) (H p g * (n-1)) (by omega) align z
  have length : s + mass p g = i + (s-i + mass v b) := by
    rw [show mass v b = mass p g from mv]
    omega
  rw [length]
  exact sorts_turns p i _ w

theorem sorts_early (hn : 2 ≤ n) (p : Perm (Fin n)) (g : ℕ)
    (pg : 0 < g) (gn : g < n) (hh : 2 ≤ H p g)
    (ne : tab p g 0 ≠ 0) (tail : ∀ j, g < j → j < n → tab p g j ≠ j)
    (low : ∃ i ≤ g, digits p g i + 1 < H p g) :
    sorts p ((H p g - 1)*(n-1)+g-1 + mass p g) := by
  have u := digit_le p g 0 (by omega)
  rw [if_pos ne] at u
  have bound (j : ℕ) (hj : j < n) : digits p g j ≤ H p g := by
    have le := digit_le p g j hj
    omega
  have endlt (j : ℕ) (gj : g < j) (hj : j < n) : digits p g j < H p g := by
    have le := digit_le p g j hj
    rw [if_pos (tail j gj hj)] at le
    omega
  have z := afterD_zero_early hn hh pg gn bound (by omega) endlt low
    (codeD_zero_exists n (by omega) (tab p g))
  refine scan_run hn p g _ _ (by omega) ?_ z
  have prod : (H p g - 1) * n = (H p g - 1) * (n-1) + (H p g - 1) := by
    rw [← Nat.mul_succ, show (n-1).succ = n by omega]
  rw [show H p g + ((H p g - 1)*(n-1)+g-1) = g + (H p g - 1) * n by omega]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_right]

end LX

-- CodeTotal
namespace LX

open Finset

variable {n : ℕ}

/-- The code counts ordinary inversions within each class and complements
the inversion count on pairs with one backward and one nonbackward start. -/
theorem codeD_total (q : ℕ → ℕ)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j) :
    (∑ i ∈ range n, codeD n q i) + 2 * A q n =
      V q n + ((range n).filter (fun i => q i < i)).card *
        (n - ((range n).filter (fun i => q i < i)).card) := by
  let b (i : ℕ) : ℕ := if q i < i then 1 else 0
  let f (i : ℕ) : ℕ := if q i < i then 0 else 1
  let cross (i j : ℕ) : ℕ :=
    if i < j ∧ i ≤ q i ∧ q j < j ∧ q j < q i then 1 else 0
  let ordinary (i j : ℕ) : ℕ := if i < j ∧ q j < q i then 1 else 0
  let lhs (i j : ℕ) := cInv n q i j + (cross i j + cross i j)
  let rhs (i j : ℕ) := ordinary i j + b i * f j
  -- Compare both directions at once, charging a mixed pair to its backward start.
  have pair (i j : ℕ) (hi : i < n) (hj : j < n) (lt : i < j) :
      lhs i j + lhs j i = rhs i j + rhs j i := by
    have qi := bounded i hi
    have qj := bounded j hj
    have ne : q i ≠ q j := fun e => lt.ne (inj i j hi hj e)
    have ji : ¬ j < i := by omega
    by_cases bi : q i < i <;> by_cases bj : q j < j <;>
      simp only [lhs, rhs, cInv, liftY, cross, ordinary, b, f, lt, ji, bi, bj,
        true_and, false_and, and_false, if_true, if_false, zero_mul, one_mul] <;>
      split_ifs <;> omega
  have symmTotal :
      (∑ i ∈ range n, ∑ j ∈ range n, (lhs i j + lhs j i)) =
        ∑ i ∈ range n, ∑ j ∈ range n, (rhs i j + rhs j i) := by
    refine sum_congr rfl ?_
    intro i hi
    refine sum_congr rfl ?_
    intro j hj
    rcases lt_trichotomy i j with lt | eq | gt
    · exact pair i j (mem_range.mp hi) (mem_range.mp hj) lt
    · subst j
      by_cases bi : q i < i <;> simp [lhs, rhs, cInv, cross, ordinary, b, f, bi]
    · simpa only [add_comm] using pair j i (mem_range.mp hj) (mem_range.mp hi) gt
  have double (u : ℕ → ℕ → ℕ) :
      (∑ i ∈ range n, ∑ j ∈ range n, (u i j + u j i)) =
        (∑ i ∈ range n, ∑ j ∈ range n, u i j) +
        (∑ i ∈ range n, ∑ j ∈ range n, u i j) := by
    have flip : (∑ i ∈ range n, ∑ j ∈ range n, u j i) =
        ∑ i ∈ range n, ∑ j ∈ range n, u i j := sum_comm
    simp only [sum_add_distrib, flip]
  rw [double lhs, double rhs] at symmTotal
  have total : (∑ i ∈ range n, ∑ j ∈ range n, lhs i j) =
      ∑ i ∈ range n, ∑ j ∈ range n, rhs i j := by omega
  -- The mixed pairs form the product of the two classes.
  have nb : (∑ i ∈ range n, b i) = ((range n).filter (fun i => q i < i)).card := by
    simp only [b, card_eq_sum_ones, sum_filter]
  have nf : (∑ i ∈ range n, f i) = n - ((range n).filter (fun i => q i < i)).card := by
    have partition : (∑ i ∈ range n, b i) + (∑ i ∈ range n, f i) = n := by
      rw [← sum_add_distrib]
      have one (i : ℕ) : b i + f i = 1 := by
        by_cases bi : q i < i <;> simp [b, f, bi]
      simp only [one, ← card_eq_sum_ones, card_range]
    omega
  have mixed : (∑ i ∈ range n, ∑ j ∈ range n, b i * f j) =
      ((range n).filter (fun i => q i < i)).card *
        (n - ((range n).filter (fun i => q i < i)).card) := by
    simp only [← mul_sum, ← sum_mul, nf, nb]
  have code : (∑ i ∈ range n, ∑ j ∈ range n, cInv n q i j) =
      ∑ i ∈ range n, codeD n q i := sum_comm
  have vx : (∑ i ∈ range n, ∑ j ∈ range n, cross i j) = A q n :=
    V_cross_eq_A q bounded inj
  simpa only [lhs, rhs, ordinary, V, sum_add_distrib, code, vx, mixed, two_mul] using total

end LX

-- Coarse
namespace LX

open Finset

theorem height_lt {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) (g : ℕ) :
    H p g < n := by
  have sub : (range n).filter (fun i => tab p g i < i) ⊆ Ico 1 n := by
    intro i hi
    obtain ⟨hin, hbi⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨by omega, mem_range.mp hin⟩
  have h := card_le_card sub
  rw [← tab_height, Nat.card_Ico] at h
  omega

theorem exists_backward {n : ℕ} (p : Equiv.Perm (Fin n)) (g : ℕ)
    (hh : 0 < H p g) : ∃ i < n, tab p g i < i := by
  rw [tab_height] at hh
  obtain ⟨i, hi⟩ := card_pos.mp hh
  obtain ⟨hin, hbi⟩ := mem_filter.mp hi
  exact ⟨i, mem_range.mp hin, hbi⟩

theorem coarse_bound {n : ℕ} (hn : 6 ≤ n) (p : Equiv.Perm (Fin n)) (g d : ℕ)
    (gn : g < n)
    (extra : d + 2 * A (tab p g) n ≤
      H p g * (2 * n - H p g - 2) + g + V (tab p g) n + H p g + n)
    (test : ∀ i, i < n → i ≤ g + 1 → tab p g i ≠ i →
      d + 2 * A (tab p g) n ≤
        H p g * (2 * n - H p g - 2) + g + V (tab p g) n + H p g)
    (flat : H p g = 0 → d ≤ g) :
    d + H p g ≤ H p g * (2 * n - H p g - 2) + 2 * (n - 1) := by
  by_cases zero : H p g = 0
  · have := flat zero
    omega
  have reserve := reserve_formula (tab p g) (tab_bounded p g) (tab_inj p g)
  rw [← tab_height] at reserve
  by_cases small : g + H p g ≤ n - 2
  · omega
  -- The tail beyond g + 1 cannot contain all the backward positions.
  obtain ⟨i, hi, hig, hbi⟩ : ∃ i < n, i ≤ g + 1 ∧ tab p g i < i := by
    by_contra none
    have sub : (range n).filter (fun i => tab p g i < i) ⊆ Ico (g + 2) n := by
      intro j hj
      obtain ⟨hjn, hbj⟩ := mem_filter.mp hj
      have jn := mem_range.mp hjn
      have late : ¬ j ≤ g + 1 := fun early => none ⟨j, jn, early, hbj⟩
      exact mem_Ico.mpr ⟨by omega, jn⟩
    have count := card_le_card sub
    rw [← tab_height, Nat.card_Ico] at count
    omega
  have sharp := test i hi hig hbi.ne
  have height := height_lt (by omega) p g
  omega

end LX

-- CodeEarly
namespace LX
open Finset

variable {n g h : ℕ}

/-- If all early positions are at height at least h-1, then
there is no early backward start and a forward arrow there can
skip only fixed positions. -/
theorem codeD_rigid (q : ℕ → ℕ) (gn : g < n)
    (bounded : ∀ i, i < n → q i < n)
    (inj : ∀ i j, i < n → j < n → q i = q j → i = j)
    (height : ((range n).filter fun k => q k < k).card = h)
    (hh : 2 ≤ h) (high : ∀ i, i ≤ g → h ≤ codeD n q i + 1) :
    (∀ i, i ≤ g → i ≤ q i) ∧ (∀ i j, i ≤ g → i < j → j < q i → q j = j) := by
  have forward (i : ℕ) (ig : i ≤ g) : i ≤ q i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra! back
      have z : codeD n q i = 0 := by
        apply sum_eq_zero
        intro k hk
        have kn := mem_range.mp hk
        have qk := bounded k kn
        have earlier : k < i → k ≤ q k := fun lt => ih k lt (by omega)
        unfold cInv liftY
        by_cases eq : k = i
        · subst k
          simp
        split_ifs <;> omega
      have ub := high i ig
      omega
  refine ⟨forward, ?_⟩
  intro i j ig ij jqi
  have qi := bounded i (by omega)
  have hi : i < n := by omega
  have sat (k : ℕ) (kn : k < n) : quota n q i k = budgetD q i k := by
    by_contra ne
    have lt : (∑ x ∈ range n, quota n q i x) < ∑ x ∈ range n, budgetD q i x :=
      sum_lt_sum (fun _ hx => quota_le q bounded hi (mem_range.mp hx))
        ⟨k, mem_range.mpr kn, lt_of_le_of_ne (quota_le q bounded hi kn) ne⟩
    rw [quota_sum q bounded inj hi, budgetD_sum, height, if_pos (show q i ≠ i by omega)] at lt
    have lb := high i ig
    omega
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hj : j < n := by omega
    have all : (range n).image q = range n := by
      have hiq : Set.InjOn q (↑(range n) : Set ℕ) :=
        fun a ha b hb => inj a b (mem_range.mp ha) (mem_range.mp hb)
      refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hiq).ge
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (bounded k (mem_range.mp hk))
    have jm : j ∈ (range n).image q := by rw [all]; exact mem_range.mpr hj
    obtain ⟨k,hk,eq⟩ := mem_image.mp jm
    have kn := mem_range.mp hk
    by_cases mid : i < k ∧ k < j
    · have fix := ih k mid.2 mid.1 (by omega)
      omega
    by_cases kj : k = j
    · exact kj ▸ eq
    have ne : k ≠ i := by
      intro e
      subst k
      omega
    have e := sat k kn
    simp only [quota, budgetD, cInv, liftY, eq, ne, false_and, if_false, Nat.add_zero] at e
    split_ifs at e <;> omega

end LX

-- ScanBounds
namespace LX
open Finset Equiv OMA.S_oeis_a186144

variable {n : ℕ}

theorem route_cost (hn : 6 ≤ n) (p : Perm (Fin n)) (g : ℕ) :
    H p g * (n-1) + g + mass p g + 2*A (tab p g) n =
      H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g := by
  have total := codeD_total _ (tab_bounded p g) (tab_inj p g)
  rw [← tab_height] at total
  change mass p g + 2*A (tab p g) n = V (tab p g) n + H p g * (n - H p g) at total
  have h := height_lt (by omega) p g
  have mul : H p g * (n-1) + H p g * (n-H p g) = H p g*(2*n-H p g-2) + H p g := by
    rw [← Nat.mul_add, ← Nat.mul_succ, show n-1+(n-H p g) = (2*n-H p g-2).succ by omega]
  omega

theorem standard_align (hn : 6 ≤ n) (h g : ℕ) :
    h + (h * (n-1) + g) ≡ g [MOD n] := by
  have e : h*n = h*(n-1)+h := by
    rw [← Nat.mul_succ, show (n-1).succ = n by omega]
  rw [show h + (h*(n-1)+g) = g + h*n by omega]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_right]

/-- Every sorting row has a directed word of the indicated length,
with at most one full turn of slack. -/
theorem route_general (hn : 6 ≤ n) (p : Perm (Fin n)) (g : ℕ) :
    ∃ m, sorts p m ∧ m ≤ H p g * (n-1) + g + mass p g + n := by
  by_cases hz : H p g = 0
  · exact ⟨g,(flat_sorts (by omega) p g hz).1,by omega⟩
  obtain ⟨i,hi,lt⟩ := exists_backward p g (by omega)
  have al : H p g + (H p g * (n-1) + g + n) ≡ g [MOD n] := by
    rw [← Nat.add_assoc]
    unfold Nat.ModEq
    rw [Nat.add_mod_right]
    exact standard_align hn _ _
  exact ⟨_, sorts_from (by omega) p g i _ hi lt.ne al (by omega), by omega⟩

/-- The single deadline test, together with the coarser estimate
which follows by counting how late the backward arrows can start. -/
theorem scan_first (n : ℕ) (hn : 6 ≤ n) (p : Perm (Fin n)) (g : ℕ) (gn : g < n) :
    let d := OMA.S_oeis_a186144.dist n p⁻¹
    let h := H p g
    let r := tab p g
    let T := h*(2*n-h-2) + g + V r n + h
    d + h ≤ h*(2*n-h-2) + 2*(n-1) ∧
    d + 2*A r n ≤ T + n ∧
    (∀ i, i < n → i ≤ g+1 → r i ≠ i → d + 2*A r n ≤ T) := by
  have eq := route_cost hn p g
  have extra : OMA.S_oeis_a186144.dist n p⁻¹ + 2*A (tab p g) n ≤
      H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g + n := by
    obtain ⟨m,w,le⟩ := route_general hn p g
    have d := (sorts_dist p w).1
    omega
  have test (i : ℕ) (hi : i < n) (hig : i ≤ g+1) (ne : tab p g i ≠ i) :
      OMA.S_oeis_a186144.dist n p⁻¹ + 2*A (tab p g) n ≤
        H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g := by
    have w := sorts_from (by omega) p g i _ hi ne (standard_align hn (H p g) g) (by omega)
    have d := (sorts_dist p w).1
    omega
  exact ⟨coarse_bound hn p g _ gn extra test
    (fun hz => (sorts_dist p (flat_sorts (by omega) p g hz).1).1),extra,test⟩

/-- Missing the earlier deadline forces rigidity of the prefix.
This variant does not require a positive count of fixed positions. -/
theorem scan_second (n : ℕ) (hn : 6 ≤ n) (p : Perm (Fin n)) (g : ℕ)
    (pg : 0 < g) (gn : g < n) (hh : 2 ≤ H p g)
    (ne : tab p g 0 ≠ 0) (tail : ∀ j, g < j → j < n → tab p g j ≠ j)
    (early : H p g*(2*n-H p g-2) + g + V (tab p g) n + H p g <
      OMA.S_oeis_a186144.dist n p⁻¹ + 2*A (tab p g) n + n) :
    (∀ i, i ≤ g → i ≤ tab p g i) ∧ (∀ i j, i ≤ g → i < j → j < tab p g i → tab p g j = j) := by
  refine codeD_rigid _ gn (tab_bounded p g) (tab_inj p g) (tab_height p g).symm hh ?_
  intro i hi
  by_contra! low
  have w := sorts_early (by omega) p g pg gn hh ne tail ⟨i,hi,low⟩
  have d := (sorts_dist p w).1
  have eq := route_cost hn p g
  have len : H p g * (n-1) = (H p g - 1) * (n-1) + (n-1) := by
    rw [← Nat.succ_mul, show (H p g - 1).succ = H p g by omega]
  omega

end LX

-- Cap
namespace LX

/-- The even sorting row J(1 2). -/
def evenP (n i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then n-1 else if i = 2 then 0 else n+1-i

/-- The odd sorting row obtained using the inverse cycle. -/
def oddP (m n i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 2 then m+1
  else if i ≤ m+1 then n+2-i else n+1-i

def diff (p : ℕ → ℕ) (i : ℕ) : ℤ :=
  max (i : ℤ) 1 - max (p i : ℤ) 1

/-- Maximal possible number of wraps of token i at rotation count k(n−1)+s. -/
def cap (n : ℕ) (k : ℤ) (s : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℤ :=
  k + (if diff p i ≤ (s:ℤ) - ((n:ℤ)-1) then 1 else 0) -
    (if (s:ℤ) < diff p i then 1 else 0)

end LX

-- Token
namespace LX

open Equiv Finset OMA.S_oeis_a186144

variable {n : ℕ}

/-- Position of the token initially at i, extended by zero. -/
def tokenPos (p : Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (p ⟨i, h⟩).val else 0

theorem tokenPos_eq (p : Perm (Fin n)) {i : ℕ} (hi : i < n) :
    tokenPos p i = (p ⟨i, hi⟩).val := by
  rw [tokenPos, dif_pos hi]

theorem token_at (p : Perm (Fin n)) {k : ℕ} (hk : k < n) :
    ∃ a < n, tokenPos p a = k ∧ ∀ i < n, tokenPos p i = k ↔ i = a := by
  let a := p.symm ⟨k, hk⟩
  have ha : p a = ⟨k, hk⟩ := p.apply_symm_apply _
  have eq : tokenPos p a.val = k := by
    rw [tokenPos_eq p a.isLt]
    exact congrArg Fin.val ha
  refine ⟨a.val, a.isLt, eq, ?_⟩
  intro i hi
  constructor
  · intro h
    rw [tokenPos_eq p hi] at h
    have e : p ⟨i, hi⟩ = p a := by rw [ha]; exact Fin.ext h
    exact congrArg Fin.val (p.injective e)
  · rintro rfl
    exact eq

/-- The inverse rotation either wraps a zero or lowers the position by one. -/
theorem token_rotate_pos (p : Perm (Fin n)) (i : ℕ) (hi : i < n) :
    (tokenPos p i = 0 ∧ tokenPos ((finRotate n)⁻¹ * p) i + 1 = n) ∨
      tokenPos p i = tokenPos ((finRotate n)⁻¹ * p) i + 1 := by
  rw [tokenPos_eq p hi, tokenPos_eq _ hi]
  let y := (finRotate n).symm (p ⟨i, hi⟩)
  change ((p ⟨i, hi⟩).val = 0 ∧ y.val + 1 = n) ∨ (p ⟨i, hi⟩).val = y.val + 1
  have h : finRotate n y = p ⟨i, hi⟩ := (finRotate n).apply_symm_apply _
  have v := congrArg Fin.val h
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate] at v
    by_cases hy : y = Fin.last m
    · rw [if_pos hy] at v
      exact Or.inl ⟨v.symm, by rw [hy, Fin.val_last]⟩
    · rw [if_neg hy] at v
      exact Or.inr v.symm

theorem token_swap_pos (hn : 6 ≤ n) (p : Perm (Fin n)) (i : ℕ) (hi : i < n) :
    max (tokenPos ((t n)⁻¹ * p) i) 1 = max (tokenPos p i) 1 := by
  rw [tokenPos_eq _ hi, tokenPos_eq p hi, t, dif_pos (show 2 ≤ n by omega), swap_inv]
  let x := p ⟨i, hi⟩
  let a : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨1, by omega⟩
  change max (swap a c x).val 1 = max x.val 1
  by_cases ha : x = a
  · rw [ha, swap_apply_left] <;> rfl
  by_cases hc : x = c
  · rw [hc, swap_apply_right] <;> rfl
  rw [swap_apply_of_ne_of_ne ha hc]

/-- Total absolute change of the lifted pair comparisons from their initial values. -/
def tokenEnergy (n : ℕ) (x : ℕ → ℕ) (e : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    if i < j then |e j - e i + (if x j < x i then 1 else 0)| else 0

theorem token_energy_congr {x y : ℕ → ℕ} (e : ℕ → ℤ)
    (h : ∀ i < n, x i = y i) : tokenEnergy n x e = tokenEnergy n y e := by
  unfold tokenEnergy
  refine sum_congr rfl ?_
  intro i hi
  refine sum_congr rfl ?_
  intro j hj
  rw [h i (mem_range.mp hi), h j (mem_range.mp hj)]

theorem token_rotate_energy {x y : ℕ → ℕ} (e : ℕ → ℤ)
    (lt : ∀ i < n, x i < n)
    (step : ∀ i < n, (x i = 0 ∧ y i + 1 = n) ∨ x i = y i + 1) :
    tokenEnergy n y (fun i => e i + if x i = 0 then 1 else 0) =
      tokenEnergy n x e := by
  unfold tokenEnergy
  refine sum_congr rfl ?_
  intro i hi
  refine sum_congr rfl ?_
  intro j hj
  have xi := lt i (mem_range.mp hi)
  have xj := lt j (mem_range.mp hj)
  have si := step i (mem_range.mp hi)
  have sj := step j (mem_range.mp hj)
  by_cases ij : i < j
  · rw [if_pos ij, if_pos ij]
    apply congrArg (fun z : ℤ => |z|)
    simp only
    split_ifs <;> omega
  · rw [if_neg ij, if_neg ij]

theorem token_abs_step (z : ℤ) (a b c d : ℕ) :
    |z + (if a < b then 1 else 0)| ≤ |z + (if c < d then 1 else 0)| + 1 := by
  have bounds := abs_le.mp (le_refl |z + (if c < d then 1 else 0)|)
  apply abs_le.mpr
  split_ifs at bounds ⊢ <;> omega

/-- Charge the only possible increase to the ordered pair of tokens
currently occupying the two exchanged positions. -/
theorem token_swap_energy {x y : ℕ → ℕ} (e : ℕ → ℤ) {a c : ℕ}
    (ha : a < n) (hc : c < n)
    (zero : ∀ i < n, x i = 0 ↔ i = a)
    (one : ∀ i < n, x i = 1 ↔ i = c)
    (step : ∀ i < n, max (y i) 1 = max (x i) 1) :
    tokenEnergy n y e ≤ tokenEnergy n x e + 1 := by
  let cost (i j : ℕ) : ℤ := if i = min a c then (if j = max a c then 1 else 0) else 0
  have total : (∑ i ∈ range n, ∑ j ∈ range n, cost i j) = 1 := by
    rw [sum_eq_single_of_mem (min a c) (mem_range.mpr (show min a c < n by omega))]
    · rw [sum_eq_single_of_mem (max a c) (mem_range.mpr (show max a c < n by omega))]
      · simp [cost]
      · intro j _ hj
        simp [cost, hj]
    · intro i _ hi
      simp [cost, hi]
  refine le_trans ?_ (le_of_eq (congrArg (fun z => tokenEnergy n x e + z) total))
  unfold tokenEnergy
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  have nonneg : 0 ≤ cost i j := by unfold cost; split_ifs <;> omega
  by_cases ij : i < j
  · rw [if_pos ij, if_pos ij]
    by_cases special : i = min a c ∧ j = max a c
    · rw [show cost i j = 1 by simp [cost, special.1, special.2]]
      exact token_abs_step _ _ _ _ _
    have small (k : ℕ) (hk : k < n) (le : x k ≤ 1) : k = a ∨ k = c := by
      rcases (show x k = 0 ∨ x k = 1 by omega) with h | h
      · exact Or.inl ((zero k hk).mp h)
      · exact Or.inr ((one k hk).mp h)
    have outside : 1 < x i ∨ 1 < x j := by
      by_cases ix : 1 < x i
      · exact Or.inl ix
      by_cases jx : 1 < x j
      · exact Or.inr jx
      have ia := small i (mem_range.mp hi) (le_of_not_gt ix)
      have ja := small j (mem_range.mp hj) (le_of_not_gt jx)
      omega
    have si := step i (mem_range.mp hi)
    have sj := step j (mem_range.mp hj)
    have same : y j < y i ↔ x j < x i := by omega
    simp only [same]
    exact le_add_of_nonneg_right nonneg
  · rw [if_neg ij, if_neg ij]
    exact le_add_of_nonneg_right nonneg

/-- When the token at position one started no further than R + 1,
the first two rotations contribute within the required prefixes. -/
theorem token_prefix {R a : ℕ} {b b' : ℕ → ℤ}
    (ha : a ≤ R + 1) (inc : b' a = b a + 1) (mono : ∀ i, b i ≤ b' i)
    (h0 : 0 ≤ b 0) (h1 : 0 ≤ b 1) (h2 : 0 ≤ b 2)
    (first : 1 ≤ R → 1 ≤ b 0 + b 1)
    (second : 2 ≤ R → 2 ≤ b 0 + b 1 + b 2) :
    1 ≤ b' 0 + b' 1 ∧ (2 ≤ R + 1 → 2 ≤ b' 0 + b' 1 + b' 2) := by
  have m0 := mono 0
  have m1 := mono 1
  have m2 := mono 2
  constructor
  · by_cases h : 1 ≤ R
    · have := first h
      omega
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> omega
  · intro h
    by_cases k : 2 ≤ R
    · have := second k
      omega
    have := first (by omega)
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;> omega

theorem token_rotation_identity {R i x y : ℕ} {e b : ℤ} (hn : 6 ≤ n)
    (step : (x = 0 ∧ y + 1 = n) ∨ x = y + 1)
    (old : (R : ℤ) = ((n : ℤ) - 1) * e + (max (i : ℤ) 1 - max (x : ℤ) 1) + b) :
    ((R + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) * (e + if x = 0 then 1 else 0) +
      (max (i : ℤ) 1 - max (y : ℤ) 1) + (b + if x = 1 then 1 else 0) := by
  by_cases h : x = 0
  · rw [if_pos h, mul_add, mul_one, if_neg (show x ≠ 1 by omega)]
    omega
  · rw [if_neg h, add_zero]
    split <;> omega

/-- Prefix invariant. The extra displacement inequality controls which
tokens can be at position one before an early rotation. -/
def tokenTrack (n : ℕ) (x : ℕ → ℕ) (l : ℕ) : Prop :=
  ∃ R S : ℕ, ∃ e b : ℕ → ℤ,
    R + S = l ∧
    (∑ i ∈ range n, e i) = (R : ℤ) ∧
    (∀ i < n, 0 ≤ b i) ∧
    (1 ≤ R → 1 ≤ b 0 + b 1) ∧
    (2 ≤ R → 2 ≤ b 0 + b 1 + b 2) ∧
    (∀ i < n, (R : ℤ) = ((n : ℤ) - 1) * e i +
      (max (i : ℤ) 1 - max (x i : ℤ) 1) + b i) ∧
    tokenEnergy n x e ≤ (S : ℤ) ∧
    (∀ i < n, i ≤ max (x i) 1 + R)

theorem token_initial (n : ℕ) : tokenTrack n (tokenPos (1 : Perm (Fin n))) 0 := by
  have init (i : ℕ) (hi : i < n) : tokenPos (1 : Perm (Fin n)) i = i := by
    rw [tokenPos_eq _ hi] <;> rfl
  refine ⟨0, 0, fun _ => 0, fun _ => 0, rfl, by simp, fun _ _ => le_rfl,
    by omega, by omega, ?_, ?_, ?_⟩
  · intro i hi
    simp [init i hi]
  · have eq : tokenEnergy n (tokenPos (1 : Perm (Fin n))) (fun _ => 0) = 0 := by
      unfold tokenEnergy
      refine sum_eq_zero ?_
      intro i hi
      refine sum_eq_zero ?_
      intro j hj
      rw [init i (mem_range.mp hi), init j (mem_range.mp hj)]
      by_cases h : i < j
      · simp [h, Nat.not_lt_of_ge h.le]
      · simp [h]
    rw [eq] <;> omega
  · intro i hi
    rw [init i hi]
    omega

theorem token_exchange (hn : 6 ≤ n) (p : Perm (Fin n)) {l : ℕ}
    (h : tokenTrack n (tokenPos p) l) :
    tokenTrack n (tokenPos ((t n)⁻¹ * p)) (l + 1) := by
  obtain ⟨R, S, e, b, len, sum, nn, first, second, rot, cost, disp⟩ := h
  refine ⟨R, S + 1, e, b, by omega, sum, nn, first, second, ?_, ?_, ?_⟩
  · intro i hi
    have hmax := token_swap_pos hn p i hi
    have eq : max (tokenPos ((t n)⁻¹ * p) i : ℤ) 1 = max (tokenPos p i : ℤ) 1 := by omega
    rw [eq]
    exact rot i hi
  · obtain ⟨a, ha, _, zero⟩ := token_at p (show 0 < n by omega)
    obtain ⟨c, hc, _, one⟩ := token_at p (show 1 < n by omega)
    have bound := token_swap_energy e ha hc zero one (token_swap_pos hn p)
    exact bound.trans (by omega)
  · intro i hi
    rw [token_swap_pos hn p i hi]
    exact disp i hi

theorem token_rotation (hn : 6 ≤ n) (p : Perm (Fin n)) {l : ℕ}
    (h : tokenTrack n (tokenPos p) l) :
    tokenTrack n (tokenPos ((finRotate n)⁻¹ * p)) (l + 1) := by
  obtain ⟨R, S, e, b, len, sum, nn, first, second, rot, cost, disp⟩ := h
  let e' : ℕ → ℤ := fun i => e i + if tokenPos p i = 0 then 1 else 0
  let b' : ℕ → ℤ := fun i => b i + if tokenPos p i = 1 then 1 else 0
  have mono (i : ℕ) : b i ≤ b' i := by
    unfold b'
    split <;> omega
  obtain ⟨c, hc, pc, _⟩ := token_at p (show 1 < n by omega)
  have early : c ≤ R + 1 := by
    have bound := disp c hc
    rw [pc] at bound
    omega
  have inc : b' c = b c + 1 := by simp [b', pc]
  obtain ⟨f, s⟩ := token_prefix early inc mono (nn 0 (by omega)) (nn 1 (by omega))
    (nn 2 (by omega)) first second
  refine ⟨R + 1, S, e', b', by omega, ?_, fun i hi => (nn i hi).trans (mono i),
    fun _ => f, s, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, pa, zero⟩ := token_at p (show 0 < n by omega)
    have unit : (∑ i ∈ range n, if tokenPos p i = 0 then (1 : ℤ) else 0) = 1 := by
      rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
      · rw [if_pos pa]
      · intro i hi ne
        exact if_neg (fun eq => ne ((zero i (mem_range.mp hi)).mp eq))
    unfold e'
    rw [sum_add_distrib, sum, unit]
    omega
  · intro i hi
    exact token_rotation_identity hn (token_rotate_pos p i hi) (rot i hi)
  · have lt (i : ℕ) (hi : i < n) : tokenPos p i < n := by
      rw [tokenPos_eq _ hi]
      exact (p ⟨i, hi⟩).isLt
    exact (token_rotate_energy e lt (token_rotate_pos p)).trans_le cost
  · intro i hi
    have old := disp i hi
    have step := token_rotate_pos p i hi
    omega

/-- Reading the reversed list by cons amounts to appending one generator
at a time to the original word. -/
theorem token_reverse (hn : 6 ≤ n) (w : List (Perm (Fin n)))
    (hw : ∀ g ∈ w, g = t n ∨ g = finRotate n) :
    tokenTrack n (tokenPos w.reverse.prod⁻¹) w.length := by
  induction w with
  | nil =>
    rw [List.reverse_nil, List.prod_nil, inv_one, List.length_nil]
    exact token_initial n
  | cons g w ih =>
    have old := ih (fun x hx => hw x (List.mem_cons_of_mem g hx))
    rw [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      mul_inv_rev, List.length_cons]
    rcases hw g List.mem_cons_self with rfl | rfl
    · exact token_exchange hn _ old
    · exact token_rotation hn _ old

/-- Rotation counts, two prefix constraints, the single-token rotation
identity, and the pair bound for any word sorting the row p. -/
theorem token_bound (hn : 6 ≤ n) (p : Perm (Fin n)) (q : ℕ → ℕ)
    (hq : ∀ i, ∀ hi : i < n, q i = (p ⟨i, hi⟩).val)
    (w : List (Perm (Fin n))) (hw : ∀ g ∈ w, g = t n ∨ g = finRotate n)
    (hp : w.prod = p⁻¹) :
    ∃ R S : ℕ, ∃ e b : ℕ → ℤ,
      R + S = w.length ∧
      (∑ i ∈ range n, e i) = (R : ℤ) ∧
      (∀ i < n, 0 ≤ b i) ∧
      (1 ≤ R → 1 ≤ b 0 + b 1) ∧
      (2 ≤ R → 2 ≤ b 0 + b 1 + b 2) ∧
      (∀ i < n, (R : ℤ) = ((n : ℤ) - 1) * e i +
        (max (i : ℤ) 1 - max (q i : ℤ) 1) + b i) ∧
      (∑ i ∈ range n, ∑ j ∈ range n,
        if i < j then |e j - e i + (if q j < q i then 1 else 0)| else 0) ≤ (S : ℤ) := by
  have h := token_reverse hn w.reverse (fun g hg => hw g (List.mem_reverse.mp hg))
  rw [List.reverse_reverse, List.length_reverse, hp, inv_inv] at h
  obtain ⟨R, S, e, b, len, sum, nn, first, second, rot, cost, _⟩ := h
  have eq (i : ℕ) (hi : i < n) : q i = tokenPos p i :=
    (hq i hi).trans (tokenPos_eq p hi).symm
  refine ⟨R, S, e, b, len, sum, nn, first, second, ?_, ?_⟩
  · intro i hi
    rw [eq i hi]
    exact rot i hi
  · exact (token_energy_congr e eq).trans_le cost

end LX

-- ParityPairs
namespace LX

open Finset

def parEq (d : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if d i % 2 = d j % 2 then 1 else 0

def parB (n : ℕ) (d : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i < j then parEq d i j else 0

def parC (n : ℕ) (d : ℕ → ℤ) (k : ℤ) : ℤ :=
  ∑ i ∈ range n, if d i % 2 = k % 2 then (1 : ℤ) else 0

theorem parEq_le_abs_add_one (d : ℕ → ℤ) (i j : ℕ) :
    parEq d i j ≤ |d j - d i + 1| := by
  unfold parEq
  rw [abs_eq_max_neg]
  split <;> omega

theorem one_sub_parEq_le_abs (d : ℕ → ℤ) (i j : ℕ) :
    1 - parEq d i j ≤ |d j - d i| := by
  unfold parEq
  rw [abs_eq_max_neg]
  split <;> omega

theorem parC_succ (n : ℕ) (d : ℕ → ℤ) (k : ℤ) :
    parC (n + 1) d k = parC n d k + (if d n % 2 = k % 2 then 1 else 0) := by
  unfold parC
  rw [sum_range_succ]

theorem parC_compare (n : ℕ) (d : ℕ → ℤ) (k l : ℤ) :
    parC n d l = if l % 2 = k % 2 then parC n d k else (n : ℤ) - parC n d k := by
  induction n with
  | zero => simp [parC]
  | succ n ih =>
    rw [parC_succ, ih, parC_succ]
    by_cases h : l % 2 = k % 2
    · simp [h]
    · simp only [if_neg h]
      by_cases hl : d n % 2 = l % 2
      · rw [if_pos hl, if_neg (by omega : d n % 2 ≠ k % 2)]
        omega
      · rw [if_neg hl, if_pos (by omega : d n % 2 = k % 2)]
        omega

-- The new pairs have second index n and first index in the class of d n.
theorem parB_succ (n : ℕ) (d : ℕ → ℤ) :
    parB (n + 1) d = parB n d + parC n d (d n) := by
  unfold parB parC
  rw [sum_range_succ]
  have hz : (∑ j ∈ range (n + 1), if n < j then parEq d n j else 0) = 0 := by
    refine sum_eq_zero ?_
    intro j hj
    have hj' := mem_range.mp hj
    rw [if_neg (by omega : ¬ n < j)]
  rw [hz, add_zero, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  simp only [sum_range_succ, if_pos (mem_range.mp hi), parEq]

theorem parB_double (n : ℕ) (d : ℕ → ℤ) (k : ℤ) :
    2 * parB n d = parC n d k ^ 2 + ((n : ℤ) - parC n d k) ^ 2 - n := by
  induction n with
  | zero => simp [parB, parC]
  | succ n ih =>
    rw [parB_succ, mul_add, ih, parC_succ, parC_compare n d k (d n), Nat.cast_succ]
    by_cases h : d n % 2 = k % 2
    · simp only [if_pos h]
      ring
    · simp only [if_neg h]
      ring

theorem parB_even (n m : ℕ) (d : ℕ → ℤ) (k : ℤ) (hn : n = 2 * m) :
    parB n d = (m : ℤ) ^ 2 - m + (parC n d k - m) ^ 2 := by
  have h : 2 * parB n d = 2 * ((m : ℤ) ^ 2 - m + (parC n d k - m) ^ 2) := by
    rw [parB_double n d k, show (n : ℤ) = 2 * (m : ℤ) by omega]
    ring
  omega

theorem parB_odd (n m : ℕ) (d : ℕ → ℤ) (k : ℤ) (hn : n = 2 * m + 1) :
    parB n d = (m : ℤ) ^ 2 + (parC n d k - m) * (parC n d k - m - 1) := by
  have h : 2 * parB n d =
      2 * ((m : ℤ) ^ 2 + (parC n d k - m) * (parC n d k - m - 1)) := by
    rw [parB_double n d k, show (n : ℤ) = 2 * (m : ℤ) + 1 by omega]
    ring
  omega

theorem parB_even_le (n m : ℕ) (d : ℕ → ℤ) (hn : n = 2 * m) :
    (m : ℤ) ^ 2 - m ≤ parB n d := by
  rw [parB_even n m d 0 hn]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem parB_odd_le (n m : ℕ) (d : ℕ → ℤ) (hn : n = 2 * m + 1) :
    (m : ℤ) ^ 2 ≤ parB n d := by
  rw [parB_odd n m d 0 hn]
  refine le_add_of_nonneg_right ?_
  by_cases h : parC n d 0 ≤ (m : ℤ)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

end LX

-- WitnessEnergy
namespace LX

open Finset

def evenD (e : ℕ → ℤ) (i : ℕ) : ℤ :=
  e i - (if i = 0 ∨ i = 2 then 0 else 1)

def oddD (e : ℕ → ℤ) (i : ℕ) : ℤ :=
  e i - (if i < 2 then 0 else 1)

/-- The only inversion after shifting the even row is (1,2). -/
theorem even_pair_diff (n : ℕ) (e : ℕ → ℤ) (i j : ℕ)
    (hij : i < j) (hj : j < n) :
    e j - e i + (if evenP n j < evenP n i then 1 else 0) =
      evenD e j - evenD e i + (if i = 1 ∧ j = 2 then 0 else 1) := by
  have hj0 : j ≠ 0 := by omega
  by_cases hi : i = 0
  · subst i
    simp [evenP, evenD, hj0] <;> split_ifs <;> omega
  have hj1 : j ≠ 1 := by omega
  by_cases hj2 : j = 2
  · have hi1 : i = 1 := by omega
    subst i j
    simp [evenP, evenD, show 0 < n - 1 by omega] <;> omega
  simp only [evenP, evenD, hi, hj0, hj1, hj2, false_or, and_false, if_false]
  split_ifs <;> omega

/-- In the shifted odd row only token 2 precedes smaller entries. -/
theorem odd_pair_diff (n m : ℕ) (e : ℕ → ℤ) (hn : n = 2 * m + 1)
    (hm : 3 ≤ m) (i j : ℕ) (hij : i < j) (hj : j < n) :
    e j - e i + (if oddP m n j < oddP m n i then 1 else 0) =
      oddD e j - oddD e i + (if i = 2 ∧ 3 ≤ j ∧ j ≤ m+1 then 0 else 1) := by
  by_cases hj2 : j < 2
  · have hi : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst i j
    simp [oddP, oddD]
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  by_cases hi2 : i < 2
  · have hsmall : oddP m n i ≤ 1 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [oddP]
    have hlarge : 1 < oddP m n j := by
      simp only [oddP, if_neg hj0, if_neg hj1]
      split_ifs <;> omega
    rw [if_neg (by omega : ¬ oddP m n j < oddP m n i),
      if_neg (by omega : ¬ (i = 2 ∧ 3 ≤ j ∧ j ≤ m+1))]
    simp only [oddD, if_neg hj2, if_pos hi2]
    omega
  have hi0 : i ≠ 0 := by omega
  have hi1 : i ≠ 1 := by omega
  have hjne : j ≠ 2 := by omega
  simp only [oddP, oddD, if_neg hj0, if_neg hj1, if_neg hjne, if_neg hi0,
    if_neg hi1, if_neg hi2, if_neg hj2]
  split_ifs <;> omega

theorem witness_pair_sum (n a b : ℕ) (v : ℤ) (ha : a < n) (hb : b < n) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i = a ∧ j = b then v else 0) = v := by
  rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
  · simp [hb]
  · intro i _ hi
    simp [hi]

/-- At (0,1) a difference of one gives two units beyond its parity bound. -/
theorem even_energy_lower (n m : ℕ) (e : ℕ → ℤ) (hn : n = 2 * m) (hm : 3 ≤ m) :
    parB n (evenD e) + (1 - 2 * parEq (evenD e) 1 2) +
      (if evenD e 1 = evenD e 0 + 1 then 2 else 0) ≤ tokenEnergy n (evenP n) e := by
  let c : ℤ := 1 - 2 * parEq (evenD e) 1 2
  let b : ℤ := if evenD e 1 = evenD e 0 + 1 then 2 else 0
  have h : (∑ i ∈ range n, ∑ j ∈ range n,
      ((if i < j then parEq (evenD e) i j else 0) +
      (if i = 1 ∧ j = 2 then c else 0) +
      (if i = 0 ∧ j = 1 then b else 0))) ≤ tokenEnergy n (evenP n) e := by
    unfold tokenEnergy
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    by_cases hij : i < j
    · rw [if_pos hij, if_pos hij, even_pair_diff n e i j hij (mem_range.mp hj)]
      by_cases hp : i = 1 ∧ j = 2
      · rw [if_pos hp, if_neg (by omega : ¬ (i = 0 ∧ j = 1)), if_pos hp]
        obtain ⟨rfl, rfl⟩ := hp
        simp only [add_zero, c]
        have hpar := one_sub_parEq_le_abs (evenD e) 1 2
        omega
      rw [if_neg hp, if_neg hp, add_zero]
      have hpar := parEq_le_abs_add_one (evenD e) i j
      by_cases hq : i = 0 ∧ j = 1
      · rw [if_pos hq]
        obtain ⟨rfl, rfl⟩ := hq
        by_cases hd : evenD e 1 = evenD e 0 + 1
        · have hz : parEq (evenD e) 0 1 = 0 := by
            unfold parEq
            split <;> omega
          simp only [b, if_pos hd, hz, abs_eq_max_neg]
          omega
        · simpa only [b, if_neg hd, add_zero] using hpar
      · simpa only [if_neg hq, add_zero] using hpar
    · rw [if_neg hij, if_neg (by omega : ¬ (i = 1 ∧ j = 2)),
        if_neg (by omega : ¬ (i = 0 ∧ j = 1)), if_neg hij]
      omega
  simp only [sum_add_distrib] at h
  rw [witness_pair_sum n 1 2 c (by omega) (by omega),
    witness_pair_sum n 0 1 b (by omega) (by omega)] at h
  exact h

theorem odd_energy_lower (n m : ℕ) (e : ℕ → ℤ) (hn : n = 2 * m + 1) (hm : 3 ≤ m) :
    parB n (oddD e) + (∑ j ∈ range n, if 3 ≤ j ∧ j ≤ m+1 then
      1 - 2 * parEq (oddD e) 2 j else 0) ≤ tokenEnergy n (oddP m n) e := by
  let corr (i j : ℕ) : ℤ :=
    if i = 2 ∧ 3 ≤ j ∧ j ≤ m+1 then 1 - 2 * parEq (oddD e) 2 j else 0
  have hc : (∑ i ∈ range n, ∑ j ∈ range n, corr i j) =
      ∑ j ∈ range n, if 3 ≤ j ∧ j ≤ m+1 then 1 - 2 * parEq (oddD e) 2 j else 0 := by
    rw [sum_eq_single_of_mem 2 (mem_range.mpr (by omega : 2 < n))]
    · simp [corr]
    · intro i _ hi
      simp [corr, hi]
  unfold parB tokenEnergy
  rw [← hc, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  unfold corr
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij, odd_pair_diff n m e hn hm i j hij (mem_range.mp hj)]
    by_cases hp : i = 2 ∧ 3 ≤ j ∧ j ≤ m+1
    · rw [if_pos hp, if_pos hp, add_zero, hp.1]
      have hpar := one_sub_parEq_le_abs (oddD e) 2 j
      omega
    · rw [if_neg hp, if_neg hp, add_zero]
      exact parEq_le_abs_add_one (oddD e) i j
  · rw [if_neg hij, if_neg (by omega : ¬ (i = 2 ∧ 3 ≤ j ∧ j ≤ m+1)), if_neg hij]
    omega

theorem odd_correction_lower (n m : ℕ) (d : ℕ → ℤ) (hn : n = 2 * m + 1) (hm : 3 ≤ m) :
    -((m : ℤ) - 1) ≤ ∑ j ∈ range n, if 3 ≤ j ∧ j ≤ m+1 then 1 - 2 * parEq d 2 j else 0 := by
  have pref (r : ℕ) (hr : r ≤ n) :
      (∑ j ∈ range n, if j < r then (1 : ℤ) else 0) = r := by
    have hf : (range n).filter (fun j => j < r) = range r := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, hf]
    simp
  calc
    -((m : ℤ) - 1) = ∑ j ∈ range n,
        ((if j < 3 then (1 : ℤ) else 0) - (if j < m+2 then 1 else 0)) := by
      rw [sum_sub_distrib, pref 3 (by omega), pref (m+2) (by omega)]
      omega
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      unfold parEq
      split_ifs <;> omega

end LX

-- CapBasic
namespace LX

variable {n : ℕ}

/-- Divide a rotation count by the positive period, keeping its residue natural. -/
theorem rotation_division (hn : 2 ≤ n) (R : ℕ) :
    ∃ (k : ℤ) (s : ℕ), s < n - 1 ∧ (R : ℤ) = k * ((n : ℤ) - 1) + s := by
  refine ⟨↑(R / (n - 1)), R % (n - 1), Nat.mod_lt _ (by omega), ?_⟩
  have h : R = R / (n - 1) * (n - 1) + R % (n - 1) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h' := congrArg (fun t : ℕ => (t : ℤ)) h
  change (R : ℤ) = ((R / (n - 1) * (n - 1) + R % (n - 1) : ℕ) : ℤ) at h'
  rw [Nat.cast_add, Nat.cast_mul, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at h'
  exact h'

variable {e : ℕ → ℤ} {R : ℤ}

/-- A further wrap beyond the capacity would exceed the available rotations. -/
theorem wrap_le_cap {s : ℕ} {p : ℕ → ℕ} {k : ℤ} {b : ℕ → ℤ}
    (hn : 2 ≤ n) (hs : s < n - 1) (hr : R = k * ((n : ℤ) - 1) + s)
    (bounded : ∀ i, i < n → p i < n) (hb : ∀ i, i < n → 0 ≤ b i)
    (rot : ∀ i, i < n → R = ((n : ℤ) - 1) * e i + diff p i + b i) :
    ∀ i, i < n → e i ≤ cap n k s p i := by
  intro i hi
  have hp := bounded i hi
  have hd : -((n : ℤ) - 1) < diff p i := by
    have hl : (1 : ℤ) ≤ max (i : ℤ) 1 := le_max_right _ _
    have hu : max (p i : ℤ) 1 ≤ (n : ℤ) - 1 := max_le (by omega) (by omega)
    unfold diff
    omega
  have hbi := hb i hi
  have hri := rot i hi
  rw [mul_comm k] at hr
  by_contra h
  have hnext : cap n k s p i + 1 ≤ e i := by omega
  have hmul := mul_le_mul_of_nonneg_left hnext (show 0 ≤ (n : ℤ) - 1 by omega)
  unfold cap at hmul
  rw [mul_add, mul_sub, mul_add, mul_one] at hmul
  split at hmul <;> split at hmul <;> simp only [mul_zero, mul_one] at hmul <;> omega

variable {c : ℕ → ℤ} {f : ℤ}

theorem slack_nonneg
    (he : (∑ i ∈ Finset.range n, e i) = R) (hc : (∑ i ∈ Finset.range n, c i) = R + f)
    (hcap : ∀ i, i < n → e i ≤ c i) : 0 ≤ f := by
  have hsum : (∑ i ∈ Finset.range n, e i) ≤ ∑ i ∈ Finset.range n, c i :=
    Finset.sum_le_sum fun i hi => hcap i (Finset.mem_range.mp hi)
  omega

theorem wrap_eq_of_slack_zero
    (he : (∑ i ∈ Finset.range n, e i) = R) (hc : (∑ i ∈ Finset.range n, c i) = R + f)
    (hcap : ∀ i, i < n → e i ≤ c i) (hf : f = 0) :
    ∀ i, i < n → e i = c i := by
  intro i hi
  have hdiff : ∀ j ∈ Finset.range n, 0 ≤ c j - e j :=
    fun j hj => sub_nonneg.mpr (hcap j (Finset.mem_range.mp hj))
  have h := Finset.single_le_sum hdiff (Finset.mem_range.mpr hi)
  rw [Finset.sum_sub_distrib, hc, he] at h
  have hle := hcap i hi
  omega

/-- With unit slack the capacity drops by one at a single token. -/
theorem wrap_eq_of_slack_one
    (he : (∑ i ∈ Finset.range n, e i) = R) (hc : (∑ i ∈ Finset.range n, c i) = R + f)
    (hcap : ∀ i, i < n → e i ≤ c i) (hf : f = 1) :
    ∃ j < n, ∀ i, i < n → e i = c i - (if i = j then 1 else 0) := by
  have hex : ∃ j < n, e j < c j := by
    by_contra h
    have hrev : (∑ i ∈ Finset.range n, c i) ≤ ∑ i ∈ Finset.range n, e i :=
      Finset.sum_le_sum fun i hi => le_of_not_gt fun hlt => h ⟨i, Finset.mem_range.mp hi, hlt⟩
    omega
  obtain ⟨j, hj, hlt⟩ := hex
  refine ⟨j, hj, ?_⟩
  have hunit : (∑ i ∈ Finset.range n, if i = j then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · exact if_pos rfl
    · intro i _ hij
      exact if_neg hij
  have hc' : (∑ i ∈ Finset.range n, (c i - (if i = j then 1 else 0))) = R + 0 := by
    rw [Finset.sum_sub_distrib, hc, hunit]
    omega
  refine wrap_eq_of_slack_zero (c := fun i => c i - (if i = j then 1 else 0)) he hc' ?_ rfl
  intro i hi
  by_cases hij : i = j
  · subst i
    rw [if_pos rfl]
    omega
  · rw [if_neg hij, sub_zero]
    exact hcap i hi

end LX

-- CapSum
namespace LX

open Finset

/-- After removing positions 0, 1 and 2, the bonus and the absence of a
deficit each hold on an initial segment. Count those two segments. -/
theorem cap_sum_of_cuts (n s a b : ℕ) (k : ℤ) (p : ℕ → ℕ)
    (hn : 3 ≤ n) (ha : a ≤ n - 3) (hb : b ≤ n - 3)
    (cuts : ∀ j < n - 3,
      (diff p (3 + j) ≤ (s : ℤ) - ((n : ℤ) - 1) ↔ j < a) ∧
      ((s : ℤ) < diff p (3 + j) ↔ ¬ j < b)) :
    (∑ i ∈ range n, cap n k s p i) =
      k * ((n : ℤ) - 1) + a + b - n + 3 +
        (cap n k s p 0 + cap n k s p 1 + cap n k s p 2 - 2 * k) := by
  have below (c : ℕ) (hc : c ≤ n - 3) :
      (∑ j ∈ range (n - 3), if j < c then (1 : ℤ) else 0) = (c : ℤ) := by
    have eq : (range (n - 3)).filter (fun j => j < c) = range c := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter (s := range (n - 3)) (fun j => j < c) (fun _ => (1 : ℤ)),
      eq, sum_const, card_range, nsmul_eq_mul, mul_one]
  have tailSum : (∑ j ∈ range (n - 3), cap n k s p (3 + j)) =
      ∑ j ∈ range (n - 3),
        (k - 1 + (if j < a then 1 else 0) + (if j < b then 1 else 0)) := by
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨bonus, deficit⟩ := cuts j (mem_range.mp hj)
    simp only [cap, bonus, deficit]
    split_ifs <;> omega
  have decomp := sum_range_add (cap n k s p) 3 (n - 3)
  rw [Nat.add_sub_of_le hn] at decomp
  rw [decomp, sum_range_succ (cap n k s p) 2, sum_range_succ (cap n k s p) 1,
    sum_range_one, tailSum, sum_add_distrib, sum_add_distrib, below a ha, below b hb,
    sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hn]
  ring

/-- Formula (7) for the even sorting row. -/
theorem cap_sum_even (n m s : ℕ) (k : ℤ) (h : 3 ≤ m) (hn : n = 2 * m)
    (hs : s < n - 1) :
    (∑ i ∈ range n, cap n k s (evenP n) i) =
      k * ((n : ℤ) - 1) + s +
        (k - m + (if 1 ≤ s then 1 else 0) + (if s = 1 then 1 else 0)) := by
  have cuts (j : ℕ) (hj : j < n - 3) :
      (diff (evenP n) (3 + j) ≤ (s : ℤ) - ((n : ℤ) - 1) ↔ j < (s - 2) / 2) ∧
      ((s : ℤ) < diff (evenP n) (3 + j) ↔ ¬ j < (n + s - 3) / 2) := by
    unfold diff evenP
    rw [if_neg (by omega : 3 + j ≠ 0), if_neg (by omega : 3 + j ≠ 1),
      if_neg (by omega : 3 + j ≠ 2)]
    omega
  rw [cap_sum_of_cuts n s ((s - 2) / 2) ((n + s - 3) / 2) k (evenP n)
    (by omega) (by omega) (by omega) cuts]
  have d0 : diff (evenP n) 0 = 0 := by simp [diff, evenP] <;> omega
  have d1 : diff (evenP n) 1 = 2 - (n : ℤ) := by simp [diff, evenP] <;> omega
  have d2 : diff (evenP n) 2 = 1 := by simp [diff, evenP] <;> omega
  simp only [cap, d0, d1, d2,
    if_neg (by omega : ¬ (0 : ℤ) ≤ (s : ℤ) - ((n : ℤ) - 1)),
    if_neg (by omega : ¬ (s : ℤ) < 0),
    if_neg (by omega : ¬ (s : ℤ) < 2 - (n : ℤ)),
    if_neg (by omega : ¬ (1 : ℤ) ≤ (s : ℤ) - ((n : ℤ) - 1))]
  split_ifs <;> omega

/-- Formula (9) for the odd sorting row. -/
theorem cap_sum_odd (n m s : ℕ) (k : ℤ) (h : 3 ≤ m) (hn : n = 2 * m + 1)
    (hs : s < n - 1) :
    (∑ i ∈ range n, cap n k s (oddP m n) i) =
      k * ((n : ℤ) - 1) + s +
        (k - ((m : ℤ) - 1) - (if 1 ≤ s then 1 else 0) +
          (if m + 1 ≤ s then 1 else 0)) := by
  have cuts (j : ℕ) (hj : j < n - 3) :
      (diff (oddP m n) (3 + j) ≤ (s : ℤ) - ((n : ℤ) - 1) ↔ j < (s - 1) / 2) ∧
      ((s : ℤ) < diff (oddP m n) (3 + j) ↔ ¬ j < (n + s - 3) / 2) := by
    unfold diff oddP
    rw [if_neg (by omega : 3 + j ≠ 0), if_neg (by omega : 3 + j ≠ 1),
      if_neg (by omega : 3 + j ≠ 2)]
    split_ifs <;> omega
  rw [cap_sum_of_cuts n s ((s - 1) / 2) ((n + s - 3) / 2) k (oddP m n)
    (by omega) (by omega) (by omega) cuts]
  have d0 : diff (oddP m n) 0 = 0 := by simp [diff, oddP] <;> omega
  have d1 : diff (oddP m n) 1 = 0 := by simp [diff, oddP] <;> omega
  have d2 : diff (oddP m n) 2 = 1 - (m : ℤ) := by simp [diff, oddP] <;> omega
  simp only [cap, d0, d1, d2,
    if_neg (by omega : ¬ (0 : ℤ) ≤ (s : ℤ) - ((n : ℤ) - 1)),
    if_neg (by omega : ¬ (s : ℤ) < 0),
    if_neg (by omega : ¬ (s : ℤ) < 1 - (m : ℤ))]
  split_ifs <;> omega

end LX

-- EvenLower
namespace LX

open Finset

theorem even_cap_first (n s : ℕ) (k : ℤ) (hn : 6 ≤ n) (hs : s = 1 ∨ s = 2) :
    cap n k s (evenP n) 0 = k ∧ cap n k s (evenP n) 1 = k + 1 ∧
      cap n k s (evenP n) 2 = k := by
  have d0 : diff (evenP n) 0 = 0 := by simp [diff, evenP] <;> omega
  have d1 : diff (evenP n) 1 = 2 - (n : ℤ) := by simp [diff, evenP] <;> omega
  have d2 : diff (evenP n) 2 = 1 := by simp [diff, evenP] <;> omega
  simp only [cap, d0, d1, d2]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- At residue one, filling all three initial capacities would account
for only one visit to position 1 among these tokens. -/
theorem even_no_saturation (n R : ℕ) (e b : ℕ → ℤ) (k : ℤ)
    (hn : 6 ≤ n) (hk : 1 ≤ k) (hr : (R : ℤ) = k * ((n : ℤ) - 1) + 1)
    (two : 2 ≤ R → 2 ≤ b 0 + b 1 + b 2)
    (rot : ∀ i, i < n → (R : ℤ) = ((n : ℤ) - 1) * e i + diff (evenP n) i + b i) :
    ¬ (e 0 = k ∧ e 1 = k + 1 ∧ e 2 = k) := by
  rintro ⟨h0, h1, h2⟩
  have hmul := mul_le_mul_of_nonneg_right hk (show 0 ≤ (n : ℤ) - 1 by omega)
  rw [one_mul] at hmul
  have ht := two (by omega)
  have d0 : diff (evenP n) 0 = 0 := by simp [diff, evenP] <;> omega
  have d1 : diff (evenP n) 1 = 2 - (n : ℤ) := by simp [diff, evenP] <;> omega
  have d2 : diff (evenP n) 2 = 1 := by simp [diff, evenP] <;> omega
  have r0 := rot 0 (by omega)
  have r1 := rot 1 (by omega)
  have r2 := rot 2 (by omega)
  rw [h0, d0] at r0
  rw [h1, d1, mul_add, mul_one] at r1
  rw [h2, d2] at r2
  rw [mul_comm k] at hr
  omega

/-- The middle block of length m−1 is exactly the class of parity k−1. -/
theorem even_saturated_parC (n m : ℕ) (e : ℕ → ℤ) (k : ℤ)
    (hm : 3 ≤ m) (hn : n = 2 * m)
    (sat : ∀ i, i < n → e i = cap n k 2 (evenP n) i) :
    parC n (evenD e) k = (m : ℤ) + 1 := by
  obtain ⟨c0, c1, c2⟩ := even_cap_first n 2 k (by omega) (Or.inr rfl)
  have first (i : ℕ) (hi : i < 3) : evenD e i = k := by
    rw [evenD, sat i (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [c0, c1, c2]
  have tail (i : ℕ) (hi : 3 ≤ i) (hi' : i < n) :
      evenD e i = if i < m + 2 then k - 1 else k - 2 := by
    have hd : diff (evenP n) i = 2 * (i : ℤ) - n - 1 := by
      unfold diff evenP
      rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1),
        if_neg (by omega : i ≠ 2)]
      omega
    rw [evenD, sat i hi', if_neg (by omega : ¬ (i = 0 ∨ i = 2)), cap, hd]
    split_ifs <;> omega
  have pref (a : ℕ) (ha : a ≤ n) :
      (∑ i ∈ range n, if i < a then (1 : ℤ) else 0) = a := by
    have eq : (range n).filter (fun i => i < a) = range a := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter (s := range n) (fun i => i < a) (fun _ => (1 : ℤ)),
      eq, sum_const, card_range, nsmul_eq_mul, mul_one]
  unfold parC
  calc
    _ = ∑ i ∈ range n,
        ((if i < 3 then (1 : ℤ) else 0) + 1 - (if i < m + 2 then 1 else 0)) := by
      refine sum_congr rfl ?_
      intro i hi
      by_cases hi3 : i < 3
      · rw [first i hi3, if_pos rfl, if_pos hi3, if_pos (by omega : i < m + 2)]
        omega
      · rw [tail i (by omega) (mem_range.mp hi), if_neg hi3]
        split_ifs <;> omega
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, pref 3 (by omega), pref (m+2) (by omega),
        sum_const, card_range, nsmul_eq_mul, mul_one]
      omega

/-- A single deficit in the first three positions either separates
the parities at (1,2) or earns the extra two units at (0,1). -/
theorem even_deficit_gain (n m : ℕ) (e : ℕ → ℤ) (k : ℤ)
    (hm : 3 ≤ m) (hn : n = 2 * m)
    (miss : ¬ (e 0 = k ∧ e 1 = k + 1 ∧ e 2 = k))
    (j : ℕ) (deficit : ∀ i, i < n →
      e i = cap n k 1 (evenP n) i - (if i = j then 1 else 0)) :
    parB n (evenD e) + 1 ≤ tokenEnergy n (evenP n) e := by
  obtain ⟨c0, c1, c2⟩ := even_cap_first n 1 k (by omega) (Or.inl rfl)
  have h0 := deficit 0 (by omega)
  have h1 := deficit 1 (by omega)
  have h2 := deficit 2 (by omega)
  rw [c0] at h0
  rw [c1] at h1
  rw [c2] at h2
  have gain : evenD e 1 % 2 ≠ evenD e 2 % 2 ∨ evenD e 1 = evenD e 0 + 1 := by
    simp [evenD]
    split_ifs at h0 h1 h2 <;> omega
  have h := even_energy_lower n m e hn hm
  unfold parEq at h
  split_ifs at h <;> omega

/-- When k < m, residue one forces k = m−1 and the unit deficit. -/
theorem even_residue_one (n m R : ℕ) (e b : ℕ → ℤ) (k : ℤ)
    (hm : 3 ≤ m) (hn : n = 2 * m) (hk : k < (m : ℤ))
    (hr : (R : ℤ) = k * ((n : ℤ) - 1) + 1)
    (he : (∑ i ∈ range n, e i) = (R : ℤ))
    (hc : (∑ i ∈ range n, cap n k 1 (evenP n) i) = (R : ℤ) + (k - m + 1 + 1))
    (hcap : ∀ i, i < n → e i ≤ cap n k 1 (evenP n) i)
    (two : 2 ≤ R → 2 ≤ b 0 + b 1 + b 2)
    (rot : ∀ i, i < n → (R : ℤ) = ((n : ℤ) - 1) * e i + diff (evenP n) i + b i) :
    k = (m : ℤ) - 1 ∧ parB n (evenD e) + 1 ≤ tokenEnergy n (evenP n) e := by
  have hf := slack_nonneg he hc hcap
  have miss := even_no_saturation n R e b k (by omega) (by omega) hr two rot
  have hne : k - (m : ℤ) + 1 + 1 ≠ 0 := by
    intro hz
    have sat := wrap_eq_of_slack_zero he hc hcap hz
    obtain ⟨c0, c1, c2⟩ := even_cap_first n 1 k (by omega) (Or.inl rfl)
    exact miss ⟨(sat 0 (by omega)).trans c0, (sat 1 (by omega)).trans c1,
      (sat 2 (by omega)).trans c2⟩
  obtain ⟨j, _, hj⟩ := wrap_eq_of_slack_one he hc hcap (by omega)
  exact ⟨by omega, even_deficit_gain n m e k hm hn miss j hj⟩

theorem even_lower (n m R S : ℕ) (e b : ℕ → ℤ) (hm : 3 ≤ m) (hn : n = 2 * m)
    (he : (∑ i ∈ range n, e i) = (R : ℤ))
    (hb : ∀ i, i < n → 0 ≤ b i)
    (two : 2 ≤ R → 2 ≤ b 0 + b 1 + b 2)
    (rot : ∀ i, i < n → (R : ℤ) = ((n : ℤ) - 1) * e i + diff (evenP n) i + b i)
    (energy : tokenEnergy n (evenP n) e ≤ (S : ℤ)) :
    3 * m ^ 2 + 3 - 4 * m ≤ R + S := by
  suffices h : ((m : ℤ) - 1) * ((n : ℤ) - 1) + 3 + ((m : ℤ) ^ 2 - m - 1) ≤
      (R : ℤ) + S by
    have eq : ((m : ℤ) - 1) * ((n : ℤ) - 1) + 3 + ((m : ℤ) ^ 2 - m - 1) =
        3 * (m : ℤ) ^ 2 + 3 - 4 * m := by
      rw [show (n : ℤ) = 2 * (m : ℤ) by omega]
      ring
    rw [eq, ← Nat.cast_pow] at h
    omega
  obtain ⟨k, s, hs, hr⟩ := rotation_division (n := n) (by omega) R
  have base := parB_even_le n m (evenD e) hn
  have cost : parB n (evenD e) - 1 ≤ (S : ℤ) := by
    have h := (even_energy_lower n m e hn hm).trans energy
    unfold parEq at h
    split_ifs at h <;> omega
  by_cases hk : (m : ℤ) ≤ k
  · have hmul := mul_le_mul_of_nonneg_right hk (show 0 ≤ (n : ℤ) - 1 by omega)
    rw [sub_mul, one_mul]
    omega
  have bounded (i : ℕ) (_hi : i < n) : evenP n i < n := by
    unfold evenP
    split_ifs <;> omega
  have hcap := wrap_le_cap (n := n) (by omega) hs hr bounded hb rot
  have hc := cap_sum_even n m s k hm hn hs
  rw [← hr] at hc
  by_cases hs1 : s = 1
  · subst s
    simp only [Nat.cast_one, if_pos (le_refl (1 : ℕ)), if_pos rfl] at hc hr
    obtain ⟨hkm, gain⟩ := even_residue_one n m R e b k hm hn (by omega) hr he hc hcap two rot
    rw [hkm] at hr
    omega
  have hf := slack_nonneg he hc hcap
  have heq : k = (m : ℤ) - 1 ∧ 2 ≤ s := by
    split_ifs at hf <;> omega
  rw [heq.1] at hr
  by_cases hs2 : s = 2
  · subst s
    have sat := wrap_eq_of_slack_zero he hc hcap (by split_ifs <;> omega)
    have hp := parB_even n m (evenD e) k hn
    rw [even_saturated_parC n m e k hm hn sat,
      show (m : ℤ) + 1 - m = 1 by omega, one_pow] at hp
    omega
  · omega

end LX

-- OddLower
namespace LX

open Finset

theorem odd_lower_prefix (n r : ℕ) (hr : r ≤ n) :
    (∑ i ∈ range n, if i < r then (1 : ℤ) else 0) = r := by
  have hf : (range n).filter (fun i => i < r) = range r := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hf]
  simp

/-- At saturation the two cuts in the capacity formula are also the
two changes of value of the shifted wrap counts. -/
theorem odd_lower_profile (n m s : ℕ) (k : ℤ) (e : ℕ → ℤ)
    (hm : 3 ≤ m) (hn : n = 2*m+1) (hs : s < n-1) (hl : m+1 ≤ s)
    (sat : ∀ i, i < n → e i = cap n k s (oddP m n) i) :
    ∀ i, i < n → oddD e i =
      if i ≤ (s+3)/2 then k else if i ≤ m+1+s/2 then k-1 else k-2 := by
  intro i hi
  unfold oddD
  rw [sat i hi]
  unfold cap
  by_cases hsmall : i < 2
  · have hd : diff (oddP m n) i = 0 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [diff, oddP] <;> omega
    rw [hd, if_pos hsmall, if_pos (by omega : i ≤ (s+3)/2)]
    split_ifs <;> omega
  rw [if_neg hsmall]
  by_cases htwo : i = 2
  · subst i
    have hd : diff (oddP m n) 2 = 1 - (m : ℤ) := by simp [diff, oddP] <;> omega
    rw [hd, if_pos (by omega : 2 ≤ (s+3)/2)]
    split_ifs <;> omega
  have cuts :
      (diff (oddP m n) i ≤ (s : ℤ) - ((n : ℤ)-1) ↔ i ≤ (s+3)/2) ∧
      ((s : ℤ) < diff (oddP m n) i ↔ ¬ i ≤ m+1+s/2) := by
    unfold diff oddP
    rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1), if_neg htwo]
    split_ifs <;> omega
  simp only [cuts.1, cuts.2]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
/-- Count both the whole parity class and the signed contribution of
the inversions starting at token 2, allowing either cut to reach its endpoint. -/
theorem odd_lower_counts (n m T U : ℕ) (d : ℕ → ℤ) (k : ℤ)
    (hn : n = 2*m+1) (ht : 3 ≤ T) (htm : T ≤ m+1)
    (hmu : m+1 ≤ U) (hu : U < n)
    (hd : ∀ i, i < n → d i = if i ≤ T then k else if i ≤ U then k-1 else k-2) :
    parC n d k = (T : ℤ) + n - U ∧
      (∑ j ∈ range n, if 3 ≤ j ∧ j ≤ m+1 then 1 - 2 * parEq d 2 j else 0) =
        (m : ℤ) + 3 - 2 * T := by
  have hp (i : ℕ) (hi : i < n) : d i % 2 = k % 2 ↔ i ≤ T ∨ U < i := by
    rw [hd i hi]
    split_ifs <;> omega
  constructor
  · unfold parC
    calc
      _ = ∑ i ∈ range n, ((if i < T+1 then (1 : ℤ) else 0) + 1 -
          (if i < U+1 then 1 else 0)) := by
        refine sum_congr rfl ?_
        intro i hi
        simp only [hp i (mem_range.mp hi)]
        split_ifs <;> omega
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, odd_lower_prefix n (T+1) (by omega),
          odd_lower_prefix n (U+1) (by omega), sum_const, card_range, nsmul_eq_mul, mul_one]
        omega
  · have htwo : d 2 = k := by rw [hd 2 (by omega), if_pos (by omega : 2 ≤ T)]
    calc
      _ = ∑ j ∈ range n, ((if j < 3 then (1 : ℤ) else 0) +
          (if j < m+2 then 1 else 0) - 2 * (if j < T+1 then (1 : ℤ) else 0)) := by
        refine sum_congr rfl ?_
        intro j hj
        have h := hp j (mem_range.mp hj)
        unfold parEq
        rw [htwo]
        split_ifs <;> omega
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, odd_lower_prefix n 3 (by omega),
          odd_lower_prefix n (m+2) (by omega), odd_lower_prefix n (T+1) (by omega)]
        omega

/-- If the residue is odd, the larger parity class contributes two
additional pairs, covering the extra unit lost at the first cut. -/
theorem odd_lower_saturated (n m s : ℕ) (k : ℤ) (e : ℕ → ℤ)
    (hm : 3 ≤ m) (hn : n = 2*m+1) (hs : s < n-1) (hl : m+1 ≤ s)
    (sat : ∀ i, i < n → e i = cap n k s (oddP m n) i) :
    (m : ℤ)^2 + m + 1 - s ≤ tokenEnergy n (oddP m n) e := by
  have profile := odd_lower_profile n m s k e hm hn hs hl sat
  obtain ⟨hc, hcorr⟩ := odd_lower_counts n m ((s+3)/2) (m+1+s/2) (oddD e) k hn
    (by omega) (by omega) (by omega) (by omega) profile
  refine le_trans ?_ (odd_energy_lower n m e hn hm)
  rw [hcorr, parB_odd n m (oddD e) k hn]
  have hsize : parC n (oddD e) k - m = 1 ∨ parC n (oddD e) k - m = 2 := by omega
  rcases hsize with h | h <;> rw [h] <;> omega

/-- Saturation at residue zero would spend no rotations at position 1
on either initial token, contradicting the first rotation. -/
theorem odd_lower_nonzero (n m R : ℕ) (k : ℤ) (e b : ℕ → ℤ)
    (hm : 3 ≤ m) (hn : n = 2*m+1) (hk : k = (m : ℤ)-1)
    (hr : (R : ℤ) = k * ((n : ℤ)-1) + (↑(0 : ℕ) : ℤ))
    (one : 1 ≤ R → 1 ≤ b 0 + b 1)
    (rot : ∀ i, i < n → (R : ℤ) = ((n : ℤ)-1) * e i + diff (oddP m n) i + b i)
    (sat : ∀ i, i < n → e i = cap n k 0 (oddP m n) i) : False := by
  have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
    (show 0 ≤ (n : ℤ)-1 by omega)
  rw [one_mul] at hmul
  have hfirst := one (by omega)
  rw [mul_comm k] at hr
  have hz (i : ℕ) (hi : i < 2) : b i = 0 := by
    have hd : diff (oddP m n) i = 0 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [diff, oddP] <;> omega
    have hc : e i = k := by
      rw [sat i (by omega)]
      unfold cap
      rw [hd]
      split_ifs <;> omega
    have h := rot i (by omega)
    rw [hc, hd] at h
    omega
  rw [hz 0 (by omega), hz 1 (by omega)] at hfirst
  omega

theorem odd_lower (n m R S : ℕ) (e b : ℕ → ℤ) (hm : 3 ≤ m) (hn : n = 2*m+1)
    (he : (∑ i ∈ range n, e i) = (R : ℤ)) (hb : ∀ i, i < n → 0 ≤ b i)
    (one : 1 ≤ R → 1 ≤ b 0 + b 1)
    (rot : ∀ i, i < n → (R : ℤ) = ((n : ℤ)-1) * e i + diff (oddP m n) i + b i)
    (energy : tokenEnergy n (oddP m n) e ≤ (S : ℤ)) :
    3*m^2 + 1 - m ≤ R+S := by
  obtain ⟨k, s, hs, hr⟩ := rotation_division (show 2 ≤ n by omega) R
  have period : (n : ℤ)-1 = 2 * (m : ℤ) := by omega
  suffices bound : 3 * (m : ℤ)^2 + 1 ≤ (R : ℤ) + S + m by
    rw [← Nat.cast_pow] at bound
    omega
  by_cases hhigh : (m : ℤ) ≤ k
  · have hrmin : 2 * (m : ℤ)^2 ≤ (R : ℤ) := by
      rw [hr, period]
      calc
        _ = (m : ℤ) * (2 * (m : ℤ)) := by ring
        _ ≤ k * (2 * (m : ℤ)) := mul_le_mul_of_nonneg_right hhigh (by omega)
        _ ≤ _ := by omega
    have hp := parB_odd_le n m (oddD e) hn
    have hc := odd_correction_lower n m (oddD e) hn hm
    have ht := (odd_energy_lower n m e hn hm).trans energy
    omega
  have bounded (i : ℕ) (hi : i < n) : oddP m n i < n := by
    unfold oddP
    split_ifs <;> omega
  have hcap := wrap_le_cap (by omega : 2 ≤ n) hs hr bounded hb rot
  have hc := cap_sum_odd n m s k hm hn hs
  rw [← hr] at hc
  have hf := slack_nonneg he hc hcap
  have hslack :
      k - ((m : ℤ)-1) - (if 1 ≤ s then 1 else 0) + (if m+1 ≤ s then 1 else 0) = 0 ∧
      k = (m : ℤ)-1 ∧ (s = 0 ∨ m+1 ≤ s) := by
    split_ifs at hf ⊢ <;> omega
  obtain ⟨hz, hk, hres⟩ := hslack
  have sat := wrap_eq_of_slack_zero he hc hcap hz
  rcases hres with hzero | hl
  · subst s
    exact (odd_lower_nonzero n m R k e b hm hn hk hr one rot sat).elim
  have hrot : (R : ℤ) = 2 * (m : ℤ)^2 - 2 * (m : ℤ) + s := by
    rw [hr, period, hk]
    ring
  have hcost := (odd_lower_saturated n m s k e hm hn hs hl sat).trans energy
  omega

end LX

-- WitnessPerm
namespace LX

/-- A row of distinct entries in range gives a permutation of the positions. -/
theorem perm_of_row (n : ℕ) (row : ℕ → ℕ)
    (bound : ∀ i, i < n → row i < n)
    (inj : ∀ i j, i < n → j < n → row i = row j → i = j) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ∀ hi : i < n, row i = (p ⟨i, hi⟩).val := by
  let f : Fin n → Fin n := fun i => ⟨row i.val, bound i.val i.isLt⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (inj i.val j.val i.isLt j.isLt (congrArg Fin.val h))
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, fun _ _ => rfl⟩

theorem even_witness (n m : ℕ) (hm : 3 ≤ m) (hn : n = 2 * m) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ∀ hi : i < n, evenP n i = (p ⟨i, hi⟩).val := by
  apply perm_of_row n (evenP n)
  · intro i hi
    unfold evenP
    split_ifs <;> omega
  · intro i j hi hj h
    unfold evenP at h
    split_ifs at h <;> omega

theorem odd_witness (n m : ℕ) (hm : 3 ≤ m) (hn : n = 2 * m + 1) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ∀ hi : i < n, oddP m n i = (p ⟨i, hi⟩).val := by
  apply perm_of_row n (oddP m n)
  · intro i hi
    unfold oddP
    split_ifs <;> omega
  · intro i j hi hj h
    unfold oddP at h
    split_ifs at h <;> omega

end LX

-- DiameterBound
namespace LX

open OMA.S_oeis_a186144

/-- A shortest sorting word for each witness realizes the distance of
its inverse, so the token bounds give lower bounds on the diameter. -/
theorem diameter_lower (n : ℕ) (hn : 6 ≤ n)
    (gen : ∀ p : Equiv.Perm (Fin n), ∃ m : ℕ, sorts p m) :
    let m := n / 2
    (if Even n then 3*m^2 + 3 - 4*m else 3*m^2 + 1 - m) ≤ OMA.S_oeis_a186144.diam n := by
  intro m
  have hdiv : m = n / 2 := rfl
  have hm : 3 ≤ m := by omega
  have shortest (p : Equiv.Perm (Fin n)) :
      ∃ w : List (Equiv.Perm (Fin n)), (∀ u ∈ w, u = t n ∨ u = finRotate n) ∧
        w.prod = p⁻¹ ∧ w.length ≤ diam n := by
    obtain ⟨_, hs⟩ := gen p
    obtain ⟨w, hw, hp, hlen⟩ := (sorts_dist p hs).2
    exact ⟨w, hw, hp, hlen.trans_le
      (Finset.le_sup (f := OMA.S_oeis_a186144.dist n) (Finset.mem_univ p⁻¹))⟩
  by_cases he : Even n
  · rw [if_pos he]
    obtain ⟨k, hk⟩ := he
    have hn' : n = 2*m := by omega
    obtain ⟨p, hrow⟩ := even_witness n m hm hn'
    obtain ⟨w, hw, hp, hd⟩ := shortest p
    obtain ⟨R, S, e, b, len, sum, nn, _, two, rot, cost⟩ :=
      token_bound hn p (evenP n) hrow w hw hp
    exact (even_lower n m R S e b hm hn' sum nn two rot cost).trans (len.trans_le hd)
  · rw [if_neg he]
    have hn' : n = 2*m+1 := by
      by_contra h
      exact he ⟨m, by omega⟩
    obtain ⟨p, hrow⟩ := odd_witness n m hm hn'
    obtain ⟨w, hw, hp, hd⟩ := shortest p
    obtain ⟨R, S, e, b, len, sum, nn, one, _, rot, cost⟩ :=
      token_bound hn p (oddP m n) hrow w hw hp
    exact (odd_lower n m R S e b hm hn' sum nn one rot cost).trans (len.trans_le hd)

end LX

-- Complete
namespace LX

theorem lower_proved : DiameterBound := by
  intro n hn
  apply diameter_lower n hn
  intro p
  obtain ⟨m, cert, _⟩ := route_general hn p 0
  exact ⟨m, cert⟩

theorem first_proved : FirstScan := scan_first

theorem second_proved : SecondScan := by
  intro n hn p g pg gn
  dsimp only
  intro hh _ ne tail early
  exact scan_second n hn p g pg gn hh ne tail early

/-- Ben Whitmore's conjecture. The counts use directed rotations only. -/
theorem count_farthest : ∀ n : ℕ, 4 < n →
    OMA.S_oeis_a186144.a n = if Even n then 1 else 2 := by
  intro n hn
  by_cases eq : n = 5
  · subst n
    rw [if_neg (show ¬ Even 5 by rintro ⟨k,hk⟩; omega)]
    exact five
  exact classification lower_proved first_proved second_proved n (by omega)

end LX

theorem OMA.solution : type_of% @OMA.S_oeis_a186144.main := by
  exact LX.count_farthest
