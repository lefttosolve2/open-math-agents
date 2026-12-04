import OMAStatements.S_mo_436184
import Mathlib

namespace Mo436184

open OMA.S_mo_436184 Multiplicative

universe u

private abbrev Lamp := Multiplicative (ULift.{u} (ZMod 2))
private abbrev Base := Multiplicative ℤ
private abbrev Wreath := Lamp.{u} ≀ᵣ Base

private def lit : Lamp.{u} := ofAdd (ULift.up 1)

private lemma lit_ne_one : (lit : Lamp.{u}) ≠ 1 := by
  intro h
  have e := congrArg (fun a : Lamp.{u} => a.toAdd.down) h
  exact one_ne_zero e

private lemma lit_mul_lit : (lit : Lamp.{u}) * lit = 1 := by
  change ofAdd (ULift.up ((1 : ZMod 2) + 1)) = ofAdd (ULift.up 0)
  congr 2

private def shiftRaw (q : ℤ) : Wreath.{u} :=
  RegularWreathProduct.inl (ofAdd q)

private def stateRaw (lamps : Finset ℤ) (q : ℤ) : Wreath.{u} :=
  ⟨fun i => if i.toAdd ∈ lamps then lit else 1, ofAdd q⟩

private def toggleRaw : Wreath.{u} :=
  stateRaw {0} 0

private lemma shiftRaw_one : (shiftRaw 0 : Wreath.{u}) = 1 := rfl

private lemma shiftRaw_mul (p q : ℤ) :
    (shiftRaw p * shiftRaw q : Wreath.{u}) = shiftRaw (p+q) := by
  exact (RegularWreathProduct.inl (D := Lamp.{u}) (Q := Base)).map_mul _ _ |>.symm

private lemma shiftRaw_zpow (q : ℤ) : (shiftRaw 1 : Wreath.{u}) ^ q = shiftRaw q := by
  have e : (ofAdd 1 : Base)^q = ofAdd q := by
    change ofAdd (q • (1 : ℤ)) = ofAdd q
    simp
  unfold shiftRaw
  rw [← map_zpow, e]

private def generated : Subgroup Wreath.{u} :=
  Subgroup.closure {shiftRaw 1, toggleRaw}

private abbrev Vert := ↥generated.{u}

private lemma shiftRaw_mem (q : ℤ) : (shiftRaw q : Wreath.{u}) ∈ generated := by
  rw [← shiftRaw_zpow]
  apply Subgroup.zpow_mem
  exact Subgroup.subset_closure (by simp)

private lemma toggleRaw_mem : (toggleRaw : Wreath.{u}) ∈ generated :=
  Subgroup.subset_closure (by simp)

private def shift (q : ℤ) : Vert.{u} := ⟨shiftRaw q, shiftRaw_mem q⟩
private def toggle : Vert.{u} := ⟨toggleRaw, toggleRaw_mem⟩

private noncomputable def gens : Finset Vert.{u} := by
  classical
  exact {shift 1, toggle}

private lemma gens_generate : Subgroup.closure (↑(gens : Finset Vert.{u}) : Set Vert) = ⊤ := by
  classical
  let T := Subgroup.closure (↑(gens : Finset Vert.{u}) : Set Vert)
  have incl : generated ≤ T.map generated.subtype := by
    apply (Subgroup.closure_le _).2
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨shift 1, Subgroup.subset_closure (by simp [gens]), rfl⟩
    · exact ⟨toggle, Subgroup.subset_closure (by simp [gens]), rfl⟩
  apply top_unique
  intro v _
  obtain ⟨z, hz, eq⟩ := incl v.property
  have e : z = v := Subtype.ext eq
  exact e ▸ hz

private lemma stateRaw_shift (a : Finset ℤ) (p q : ℤ) :
    (stateRaw a p * shiftRaw q : Wreath.{u}) = stateRaw a (p+q) := by
  ext i <;> simp [stateRaw, shiftRaw, RegularWreathProduct.inl]

private lemma raw_conjugate (q : ℤ) :
    (shiftRaw q * toggleRaw * shiftRaw (-q) : Wreath.{u}) = stateRaw {q} 0 := by
  ext i
  · have eq : (ofAdd q)⁻¹ * i = (1 : Base) ↔ i.toAdd = q := by
      change -q + i.toAdd = 0 ↔ i.toAdd = q
      omega
    simp [shiftRaw, toggleRaw, stateRaw, RegularWreathProduct.inl, eq]
  · change ofAdd ((q + 0) + -q) = ofAdd 0
    simp

private lemma raw_insert (a : Finset ℤ) (q : ℤ) (ha : q ∉ a) :
    (stateRaw a 0 * stateRaw {q} 0 : Wreath.{u}) = stateRaw (insert q a) 0 := by
  ext i
  · by_cases hi : i.toAdd = q
    · simp [stateRaw, hi, ha]
    · simp [stateRaw, hi]
  · rfl

private lemma stateRaw_mem (lamps : Finset ℤ) (q : ℤ) :
    (stateRaw lamps q : Wreath.{u}) ∈ generated := by
  have e : ∀ a : Finset ℤ, (stateRaw a 0 : Wreath.{u}) ∈ generated := by
    intro a
    induction a using Finset.induction_on with
    | empty =>
      have h : (stateRaw ∅ 0 : Wreath.{u}) = 1 := by ext i <;> simp [stateRaw]
      rw [h]
      exact (generated : Subgroup Wreath.{u}).one_mem
    | insert i a hi ih =>
      rw [← raw_insert _ _ hi, ← raw_conjugate]
      exact generated.mul_mem ih
        (generated.mul_mem (generated.mul_mem (shiftRaw_mem _) toggleRaw_mem) (shiftRaw_mem _))
  have eq : (stateRaw lamps 0 * shiftRaw q : Wreath.{u}) = stateRaw lamps q := by
    simpa using stateRaw_shift lamps 0 q
  exact eq ▸ generated.mul_mem (e lamps) (shiftRaw_mem q)

private def state (lamps : Finset ℤ) (q : ℤ) : Vert.{u} :=
  ⟨stateRaw lamps q, stateRaw_mem lamps q⟩

private def position (x : Vert.{u}) : ℤ := x.val.right.toAdd

private def config (x : Vert.{u}) : Base → Lamp.{u} := x.val.left

private lemma position_state (a : Finset ℤ) (q : ℤ) : position (state a q : Vert.{u}) = q := rfl

private lemma config_shift (x : Vert.{u}) (q : ℤ) : config (x * shift q) = config x := by
  funext i
  change x.val.left i * (1 : Lamp.{u}) = x.val.left i
  exact mul_one _

private lemma position_shift (x : Vert.{u}) (q : ℤ) : position (x * shift q) = position x + q := rfl

private lemma shift_add (p q : ℤ) : (shift p * shift q : Vert.{u}) = shift (p+q) :=
  Subtype.ext (shiftRaw_mul p q)

private lemma state_shift (a : Finset ℤ) (p q : ℤ) :
    (state a p * shift q : Vert.{u}) = state a (p+q) :=
  Subtype.ext (stateRaw_shift a p q)

private lemma state_injective : Function.Injective (fun p : Finset ℤ × ℤ => state p.1 p.2 : _ → Vert.{u}) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  have hpos : p=q := congrArg position h
  have hcfg := congrArg config h
  have hab : a=b := by
    ext i
    have e : (if i ∈ a then lit else (1 : Lamp.{u})) = if i ∈ b then lit else 1 :=
      congrFun hcfg (ofAdd i)
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp_all [lit_ne_one, lit_ne_one.symm]
  subst q
  subst b
  rfl

private lemma shift_zero : (shift 0 : Vert.{u}) = 1 := Subtype.ext shiftRaw_one

private lemma infinite_vert : Infinite Vert.{u} :=
  Infinite.of_injective (fun q : ℤ => shift q) (fun _ _ h => congrArg position h)

private lemma toggle_ne_one : (toggle : Vert.{u}) ≠ 1 := by
  intro h
  exact lit_ne_one (congrArg (fun x => config x (ofAdd 0)) h)

private lemma toggle_sq : (toggle : Vert.{u}) * toggle = 1 := by
  apply Subtype.ext
  change (toggleRaw : Wreath.{u}) * toggleRaw = 1
  ext i
  · by_cases hi : i = 1 <;>
      simp [toggleRaw, stateRaw, hi, lit_mul_lit]
  · rfl

private def flip (a : Finset ℤ) (p : ℤ) : Finset ℤ :=
  if p ∈ a then a.erase p else insert p a

private lemma state_toggle (a : Finset ℤ) (p : ℤ) :
    (state a p * toggle : Vert.{u}) = state (flip a p) p := by
  apply Subtype.ext
  change (stateRaw a p * toggleRaw : Wreath.{u}) = stateRaw (flip a p) p
  ext i
  · have e : (ofAdd p)⁻¹ * i = (1 : Base) ↔ i.toAdd = p := by
      change -p + i.toAdd = 0 ↔ i.toAdd = p
      omega
    by_cases hi : i.toAdd = p <;> by_cases ha : p ∈ a <;>
      simp [stateRaw, toggleRaw, flip, hi, ha, e, lit_mul_lit]
  · simp [stateRaw, toggleRaw]

private noncomputable abbrev graph : SimpleGraph Vert.{u} := cayley gens

private lemma adj_mul (x s : Vert.{u}) (hs : s ∈ gens) (hn : s ≠ 1) :
    graph.Adj x (x*s) :=
  ⟨fun h => hn (mul_left_cancel (h.symm.trans (mul_one x).symm)), Or.inl ⟨s, hs, rfl⟩⟩

private lemma adj_shift_one (x : Vert.{u}) : graph.Adj x (x*shift 1) := by
  classical
  apply adj_mul x _ (by simp [gens])
  intro eq
  have e := congrArg position eq
  change (1 : ℤ) = 0 at e
  omega

private lemma adj_shift_neg (x : Vert.{u}) : graph.Adj x (x*shift (-1)) := by
  have h := (adj_shift_one (x*shift (-1))).symm
  simpa only [mul_assoc, shift_add, show (-1 : ℤ)+1=0 by decide, shift_zero, mul_one] using h

private lemma adj_toggle (x : Vert.{u}) : graph.Adj x (x*toggle) := by
  classical
  exact adj_mul x _ (by simp [gens]) toggle_ne_one

private lemma adj_cases {x y : Vert.{u}} (h : graph.Adj x y) :
    y = x*shift 1 ∨ y = x*shift (-1) ∨ y = x*toggle := by
  classical
  rcases h.2 with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
  · simp only [gens, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr e.symm)
  · simp only [gens, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · right
      left
      rw [← e, mul_assoc, shift_add, show (1 : ℤ)+(-1)=0 by decide, shift_zero, mul_one]
    · right
      right
      rw [← e, mul_assoc, toggle_sq, mul_one]

private lemma shift_distance_signed (x : Vert.{u}) (sign : ℤ) (hs : sign = 1 ∨ sign = -1)
    (n : ℕ) :
    graph.Reachable x (x*shift (sign*(n:ℤ))) ∧ graph.dist x (x*shift (sign*(n:ℤ))) ≤ n := by
  induction n with
  | zero =>
    simp [shift_zero]
  | succ n ih =>
    have hstep : graph.Adj (x*shift (sign*(n:ℤ))) ((x*shift (sign*(n:ℤ)))*shift sign) := by
      rcases hs with rfl | rfl
      · apply adj_shift_one
      · apply adj_shift_neg
    have eq : ((x*shift (sign*(n:ℤ)))*shift sign) = x*shift (sign*((n+1:ℕ):ℤ)) := by
      rw [mul_assoc, shift_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [eq] at hstep
    exact ⟨ih.1.trans hstep.reachable,
      (ih.1.dist_triangle_left _).trans (by
        have hdist : graph.dist _ _ ≤ 1 := SimpleGraph.dist_le hstep.toWalk
        exact add_le_add ih.2 hdist)⟩

private lemma shift_distance (x : Vert.{u}) (d : ℤ) :
    graph.Reachable x (x*shift d) ∧ graph.dist x (x*shift d) ≤ d.natAbs := by
  cases d with
  | ofNat n => simpa using shift_distance_signed x 1 (Or.inl rfl) n
  | negSucc n =>
    have eq : (-1 : ℤ) * ((n+1 : ℕ) : ℤ) = Int.negSucc n := by omega
    rw [show (Int.negSucc n).natAbs = n+1 by rfl]
    rw [← eq]
    exact shift_distance_signed x (-1) (Or.inr rfl) (n+1)

private lemma turn_off (a : Finset ℤ) (p i : ℤ) (hi : i ∈ a) :
    graph.Reachable (state a p : Vert.{u}) (state (a.erase i) p) ∧
      graph.dist (state a p : Vert.{u}) (state (a.erase i) p) ≤ 2*(i-p).natAbs+1 := by
  have fa := shift_distance (state a p : Vert.{u}) (i-p)
  have fb := adj_toggle (state a i : Vert.{u})
  have fc := shift_distance (state (a.erase i) i : Vert.{u}) (p-i)
  rw [state_shift, show p+(i-p)=i by omega] at fa
  rw [state_toggle, flip, if_pos hi] at fb
  rw [state_shift, show i+(p-i)=p by omega] at fc
  have e : (p-i).natAbs = (i-p).natAbs := by rw [← Int.natAbs_neg]; congr 1; omega
  have one := fa.1.dist_triangle_left (state (a.erase i) p)
  have two := fb.reachable.dist_triangle_left (state (a.erase i) p)
  have hb : graph.dist (state a i : Vert.{u}) (state (a.erase i) i) ≤ 1 :=
    SimpleGraph.dist_le fb.toWalk
  refine ⟨fa.1.trans (fb.reachable.trans fc.1), ?_⟩
  omega

private def width (r : ℕ) : ℕ := 2*r

private def count (r : ℕ) : ℕ := 2^r

private def length (r : ℕ) : ℕ := count r * width r

private noncomputable def interval (r : ℕ) : Finset ℤ := Finset.Ico 0 (length r : ℤ)

private noncomputable def block (r : ℕ) (j : Fin (count r)) : Finset ℤ :=
  Finset.Ico ((j.val : ℤ) * width r) (((j.val : ℤ)+1) * width r)

private lemma width_pos (r : ℕ) (hr : 0 < r) : 0 < width r := by
  unfold width
  omega

private lemma count_pos (r : ℕ) : 0 < count r := pow_pos (by decide) _

private lemma length_pos (r : ℕ) (hr : 0 < r) : 0 < length r :=
  Nat.mul_pos (count_pos r) (width_pos r hr)

private lemma block_subset (r : ℕ) (j : Fin (count r)) : block r j ⊆ interval r := by
  intro i hi
  simp only [block, interval, Finset.mem_Ico] at *
  have hj : (j.val : ℤ) + 1 ≤ count r := by exact_mod_cast j.isLt
  have hw : (0 : ℤ) ≤ width r := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_right hj hw
  push_cast [length]
  exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hw) hi.1, lt_of_lt_of_le hi.2 h⟩

private lemma interval_card (r : ℕ) : (interval r).card = length r := by
  simp [interval, Int.card_Ico]

private lemma block_card (r : ℕ) (j : Fin (count r)) : (block r j).card = width r := by
  simp only [block, Int.card_Ico]
  rw [show ((j.val : ℤ)+1) * width r - (j.val : ℤ) * width r = width r by ring]
  simp

private lemma block_close (r : ℕ) (j : Fin (count r)) {p i : ℤ} (hp : p ∈ block r j)
    (hi : i ∈ block r j) : (i-p).natAbs ≤ width r := by
  simp only [block, Finset.mem_Ico, add_mul, one_mul] at hp hi
  omega

private lemma block_cover (r : ℕ) (hr : 0 < r) {p : ℤ} (hp : p ∈ interval r) :
    ∃ j : Fin (count r), p ∈ block r j := by
  simp only [interval, Finset.mem_Ico] at hp
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le hp.1
  subst p
  have hn : n < count r * width r := by exact_mod_cast hp.2
  have hw : 0 < width r := width_pos r hr
  let j : Fin (count r) := ⟨n / width r, (Nat.div_lt_iff_lt_mul hw).2 hn⟩
  refine ⟨j, ?_⟩
  simp only [block, Finset.mem_Ico]
  have low : (n / width r) * width r ≤ n := Nat.div_mul_le_self _ _
  have high : n < (n / width r+1) * width r := by
    have e : n % width r + (n / width r) * width r = n := by
      simpa only [mul_comm] using Nat.mod_add_div n (width r)
    have hlt : n % width r < width r := Nat.mod_lt _ hw
    rw [Nat.add_mul, one_mul]
    omega
  exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩

private noncomputable def bad (r : ℕ) : Finset (Finset ℤ) :=
  Finset.univ.biUnion (fun j : Fin (count r) => ((interval r) \ (block r j)).powerset)

private noncomputable def good (r : ℕ) : Finset (Finset ℤ) :=
  (interval r).powerset \ bad r

private lemma mem_bad {r : ℕ} {a : Finset ℤ} :
    a ∈ bad r ↔ ∃ j : Fin (count r), a ⊆ (interval r) \ (block r j) := by
  simp [bad]

private lemma bad_subset (r : ℕ) : bad r ⊆ (interval r).powerset := by
  intro a ha
  obtain ⟨j, hj⟩ := mem_bad.mp ha
  exact Finset.mem_powerset.mpr (hj.trans Finset.sdiff_subset)

private lemma mem_good {r : ℕ} {a : Finset ℤ} :
    a ∈ good r ↔ a ⊆ interval r ∧ a ∉ bad r := by
  simp [good]

private lemma bad_count (r : ℕ) : (bad r).card ≤ count r * 2^(length r-width r) := by
  have h (j : Fin (count r)) (_ : j ∈ Finset.univ) :
      (((interval r) \ (block r j)).powerset).card ≤ 2^(length r-width r) := by
    simp [Finset.card_powerset, Finset.card_sdiff_of_subset (block_subset r j),
      interval_card, block_card]
  simpa [bad] using Finset.card_biUnion_le_card_mul
    (Finset.univ : Finset (Fin (count r))) (fun j => ((interval r) \ (block r j)).powerset) _ h

private lemma width_le_length (r : ℕ) : width r ≤ length r :=
  Nat.le_mul_of_pos_left _ (count_pos r)

private lemma r_le_length (r : ℕ) : r ≤ length r := by
  have h := width_le_length r
  unfold width at h
  omega

private lemma bad_scaled (r : ℕ) : count r * (bad r).card ≤ 2 ^ length r := by
  calc
    count r * (bad r).card ≤ count r * (count r * 2^(length r-width r)) :=
      Nat.mul_le_mul_left _ (bad_count r)
    _ = 2 ^ length r := by
      unfold count
      rw [← mul_assoc, ← pow_add, ← pow_add]
      congr 1
      have h := width_le_length r
      unfold width at h ⊢
      omega

private lemma good_twice (r : ℕ) (hr : 0 < r) : 2 ^ length r ≤ 2 * (good r).card := by
  unfold good
  rw [Finset.card_sdiff_of_subset (bad_subset _), Finset.card_powerset, interval_card]
  have bc := bad_scaled r
  have hc : 2 ≤ count r := by
    unfold count
    exact (show 2^1≤2^r from Nat.pow_le_pow_right (by decide) hr)
  have bd : 2 * (bad r).card ≤ 2 ^ length r :=
    (Nat.mul_le_mul_right _ hc).trans bc
  omega

private noncomputable def box (lamps : Finset (Finset ℤ)) (positions : Finset ℤ) :
    Finset Vert.{u} :=
  (lamps ×ˢ positions).map ⟨fun p => state p.1 p.2, state_injective⟩

private lemma mem_box (x : Vert.{u}) (lamps : Finset (Finset ℤ)) (positions : Finset ℤ) :
    x ∈ box lamps positions ↔ ∃ a ∈ lamps, ∃ p ∈ positions, x = state a p := by
  classical
  simp only [box, Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨a,p⟩, ⟨ha,hp⟩, eq⟩
    exact ⟨a,ha,p,hp,eq.symm⟩
  · rintro ⟨a,ha,p,hp,eq⟩
    exact ⟨(a,p),⟨ha,hp⟩,eq.symm⟩

private lemma box_card (lamps : Finset (Finset ℤ)) (positions : Finset ℤ) :
    (box lamps positions : Finset Vert.{u}).card = lamps.card * positions.card := by
  simp [box]

private noncomputable def candidate (r : ℕ) : Finset Vert.{u} :=
  box (good r) (interval r)

private lemma candidate_size (r : ℕ) (hr : 0 < r) :
    length r * 2 ^ length r ≤ 2 * (candidate r : Finset Vert.{u}).card := by
  rw [candidate, box_card, interval_card, ← mul_assoc, mul_comm (2 * _)]
  exact Nat.mul_le_mul_left _ (good_twice r hr)

private lemma state_mem_box (a : Finset ℤ) (p : ℤ)
    (lamps : Finset (Finset ℤ)) (positions : Finset ℤ) :
    (state a p : Vert.{u}) ∈ box lamps positions ↔ a ∈ lamps ∧ p ∈ positions := by
  rw [mem_box]
  constructor
  · rintro ⟨b,hb,q,hq,eq⟩
    have e : (a,p) = (b,q) := state_injective eq
    simpa [← e] using (show (b,q) ∈ lamps ×ˢ positions from Finset.mem_product.mpr ⟨hb,hq⟩)
  · rintro ⟨ha,hp⟩
    exact ⟨a,ha,p,hp,rfl⟩

private lemma candidate_nonempty (r : ℕ) (hr : 0 < r) :
    (candidate r : Finset Vert.{u}).Nonempty := by
  apply Finset.card_pos.mp
  have huge := candidate_size.{u} r hr
  have pos : 0 < length r * 2 ^ length r := Nat.mul_pos (length_pos r hr) (pow_pos (by decide) _)
  omega

private def exitPositions (r : ℕ) : Finset ℤ := {-1, (length r : ℤ)}

private lemma exit_positions_card (r : ℕ) : (exitPositions r).card ≤ 2 := by
  have e : (-1 : ℤ) ∉ ({(length r : ℤ)} : Finset ℤ) := by simp
  rw [exitPositions, Finset.card_insert_of_notMem e, Finset.card_singleton]

private lemma flip_subset {a b : Finset ℤ} {p : ℤ} (ha : a ⊆ b) (hp : p ∈ b) :
    flip a p ⊆ b := by
  unfold flip
  split
  · exact Finset.erase_subset _ _ |>.trans ha
  · exact Finset.insert_subset_iff.mpr ⟨hp,ha⟩

private noncomputable def boundaryCover (r : ℕ) : Finset Vert.{u} := by
  classical
  exact box ((interval r).powerset) (exitPositions r) ∪ box (bad r) (interval r)

private lemma boundary_subset (r : ℕ) :
    outerBoundary graph (candidate r : Finset Vert.{u}) ⊆ ↑(boundaryCover r) := by
  classical
  intro x hx
  change x ∈ boundaryCover r
  unfold boundaryCover
  obtain ⟨hout,y,hy,edge⟩ := hx
  obtain ⟨a,ha,p,hp,rfl⟩ := (mem_box y (good r) (interval r)).mp hy
  have sa := (mem_good.mp ha).1
  have haall := Finset.mem_powerset.mpr sa
  have p_bounds : 0 ≤ p ∧ p < length r := Finset.mem_Ico.mp hp
  rcases adj_cases edge with e | e | e
  · rw [state_shift] at e
    subst x
    have hpout : p+1 ∉ interval r := fun hs =>
      hout ((state_mem_box a _ _ _).mpr ⟨ha,hs⟩)
    have hpos : p+1 = length r := by
      simp only [interval, Finset.mem_Ico] at hpout
      omega
    apply Finset.mem_union.mpr
    left
    exact (state_mem_box _ _ _ _).mpr ⟨haall, by simp [exitPositions,hpos]⟩
  · rw [state_shift] at e
    subst x
    have hpout : p+(-1) ∉ interval r := fun hs =>
      hout ((state_mem_box a _ _ _).mpr ⟨ha,hs⟩)
    have hpos : p+(-1) = -1 := by
      simp only [interval, Finset.mem_Ico] at hpout
      omega
    apply Finset.mem_union.mpr
    left
    exact (state_mem_box _ _ _ _).mpr ⟨haall, by simp [exitPositions,hpos]⟩
  · rw [state_toggle] at e
    subst x
    have hbad : flip a p ∈ bad r := by
      by_contra hb
      exact hout ((state_mem_box _ _ _ _).mpr ⟨mem_good.mpr ⟨flip_subset sa hp,hb⟩,hp⟩)
    apply Finset.mem_union.mpr
    right
    exact (state_mem_box _ _ _ _).mpr ⟨hbad,hp⟩

private lemma boundary_size (r : ℕ) :
    (outerBoundary graph (candidate r : Finset Vert.{u})).ncard ≤
      (width r+2) * 2^length r := by
  classical
  have hb : (bad r).card * length r ≤ width r * 2^length r := by
    calc
      (bad r).card * length r = width r * (count r * (bad r).card) := by
        unfold length
        ac_rfl
      _ ≤ width r * 2^length r := Nat.mul_le_mul_left _ (bad_scaled r)
  calc
    _ ≤ (boundaryCover r : Finset Vert.{u}).card := by
      simpa using Set.ncard_le_ncard (boundary_subset.{u} r) (Finset.finite_toSet _)
    _ ≤ 2^length r * 2 + (bad r).card * length r := by
      unfold boundaryCover
      refine (Finset.card_union_le _ _).trans ?_
      simp only [box_card, Finset.card_powerset, interval_card]
      have h := Nat.mul_le_mul_left (2 ^ length r) (exit_positions_card r)
      omega
    _ ≤ _ := by
      rw [add_mul, mul_comm 2 (2^length r)]
      omega

private lemma clear_lamps (a b : Finset ℤ) (p : ℤ) (D : ℕ)
    (hb : ∀ i ∈ b, (i-p).natAbs ≤ D) :
    graph.Reachable (state a p : Vert.{u}) (state (a\b) p) ∧
      graph.dist (state a p : Vert.{u}) (state (a\b) p) ≤ b.card*(2*D+1) := by
  induction b using Finset.induction_on generalizing a with
  | empty => simp
  | insert i b hi ih =>
    have close := hb i (Finset.mem_insert_self _ _)
    have htail : ∀ j ∈ b, (j-p).natAbs ≤ D := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    by_cases ha : i ∈ a
    · have eq : a \ insert i b = (a.erase i) \ b := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [eq]
      have hmove := turn_off a p i ha
      have hrec := ih (a.erase i) htail
      refine ⟨hmove.1.trans hrec.1, ?_⟩
      have tri := hmove.1.dist_triangle_left (state ((a.erase i)\b) p)
      omega
    · have eq : a \ insert i b = a \ b := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        by_cases h : j=i
        · subst j
          simp [ha]
        · simp [h]
      rw [eq]
      exact ⟨(ih a htail).1, (ih a htail).2.trans (Nat.le_add_right _ _)⟩

private lemma radius_bound (r : ℕ) (hr : 0 < r) :
    inradius graph (candidate r : Finset Vert.{u}) ≤ width r*(2*width r+1) := by
  unfold inradius
  have zero_mem : (0 : ℕ) ∈ {s : ℕ | ∃ v ∈ (candidate r : Finset Vert.{u}),
      ∀ w : Vert.{u}, graph.dist v w < s → w ∈ candidate r} := by
    obtain ⟨x,hx⟩ := candidate_nonempty.{u} r hr
    exact ⟨x,hx, by simp⟩
  apply csSup_le ⟨0,zero_mem⟩
  intro s hs
  obtain ⟨v,hv,hball⟩ := hs
  obtain ⟨a,ha,p,hp,rfl⟩ := (mem_box v (good r) (interval r)).mp hv
  obtain ⟨j,hj⟩ := block_cover r hr hp
  have hdist := (clear_lamps a (block r j) p (width r) (fun i hi => block_close r j hj hi)).2
  rw [block_card] at hdist
  by_contra! contra
  have badlamp : a \ block r j ∈ bad r := by
    apply mem_bad.mpr
    exact ⟨j, fun i hi => by
      rw [Finset.mem_sdiff] at hi ⊢
      exact ⟨(mem_good.mp ha).1 hi.1,hi.2⟩⟩
  have hv := hball (state (a\block r j) p) (hdist.trans_lt contra)
  exact (mem_good.mp ((state_mem_box _ _ _ _).mp hv).1).2 badlamp

private lemma mem_candidate_iff (r : ℕ) (x : Vert.{u}) :
    x ∈ candidate r ↔
      (∃ a ∈ good r, config x = (stateRaw a 0).left) ∧ position x ∈ interval r := by
  constructor
  · intro hm
    obtain ⟨a,ha,p,hp,rfl⟩ := (mem_box x (good r) (interval r)).mp hm
    exact ⟨⟨a,ha,rfl⟩,hp⟩
  · rintro ⟨⟨a,ha,eq⟩,hp⟩
    have e : x = state a (position x) := Subtype.ext (RegularWreathProduct.ext eq rfl)
    exact (mem_box x (good r) (interval r)).mpr ⟨a,ha,position x,hp,e⟩

private lemma infinite_complement (r : ℕ) :
    InfiniteComplementComponents graph (candidate r : Finset Vert.{u}) := by
  classical
  let exterior : Set Vert.{u} := (↑(candidate r : Finset Vert.{u}))ᶜ
  change ∀ v : exterior, Set.Infinite {w : exterior | (graph.induce exterior).Reachable v w}
  intro v
  let x : Vert.{u} := v.val
  let d : ℤ := if position x < 0 then -1 else 1
  have hd : d = 1 ∨ d = -1 := by unfold d; split <;> simp
  have h_outside (n : ℕ) : x * shift (d * (n : ℤ)) ∈ exterior := by
    change x * shift (d * (n : ℤ)) ∉ candidate r
    rw [mem_candidate_iff, config_shift, position_shift]
    by_cases h : position x ∈ interval r
    · have hnot : ¬ (∃ a ∈ good r, config x = (stateRaw a 0).left) := by
        intro hg
        exact v.property ((mem_candidate_iff r x).mpr ⟨hg,h⟩)
      simp [hnot]
    · have hnot : position x + d * (n : ℤ) ∉ interval r := by
        simp only [interval, Finset.mem_Ico] at h ⊢
        by_cases he : position x < 0
        · unfold d
          rw [if_pos he, neg_one_mul]
          omega
        · unfold d
          rw [if_neg he, one_mul]
          omega
      simp [hnot]
  let ray (n : ℕ) : exterior := ⟨x*shift (d*(n : ℤ)), h_outside n⟩
  have ray_inj : Function.Injective ray := by
    intro n m h
    have e := congrArg (fun w : exterior => position w.val) h
    change position (x * shift (d * (n : ℤ))) = position (x * shift (d * (m : ℤ))) at e
    simp only [position_shift] at e
    rcases hd with hd | hd <;> rw [hd] at e <;> simp at e <;> omega
  have rays (n : ℕ) : (graph.induce exterior).Reachable v (ray n) := by
    induction n with
    | zero =>
      have e : ray 0 = v := by
        apply Subtype.ext
        change x*shift (d * (0 : ℤ)) = x
        simp [shift_zero]
      rw [e]
    | succ n ih =>
      have hh : (graph.induce exterior).Adj (ray n) (ray (n+1)) := by
        change graph.Adj (x*shift (d * (n : ℤ))) (x*shift (d * ((n+1 : ℕ) : ℤ)))
        have e : x*shift (d * ((n+1 : ℕ) : ℤ)) = (x*shift (d * (n : ℤ)))*shift d := by
          rw [mul_assoc, shift_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        rw [e]
        rcases hd with hd | hd
        · rw [hd]
          exact adj_shift_one _
        · rw [hd]
          exact adj_shift_neg _
      exact ih.trans hh.reachable
  apply (Set.infinite_range_of_injective ray_inj).mono
  rintro _ ⟨n,rfl⟩
  exact rays n

open Filter in
private lemma exponential_contradiction (D s : ℝ) (hD : 0 < D)
    (bound : ∀ r : ℕ, 0 < r → (2:ℝ)^r ≤ D * (r:ℝ)^s) : False := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := isLittleO_rpow_exp_pos_mul_atTop s hlog
  have hδ : 0 < 1 / (2 * D) := by positivity
  have hReal : ∀ᶠ x : ℝ in atTop,
      ‖x^s‖ ≤ (1 / (2*D)) * ‖Real.exp (Real.log 2 * x)‖ := hl.bound hδ
  have hNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hReal
  obtain ⟨r, h, hr⟩ := (hNat.and (eventually_gt_atTop (0 : ℕ))).exists
  have hexp : Real.exp (Real.log 2 * r) = (2 : ℝ)^r := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  change ‖(r : ℝ)^s‖ ≤ (1 / (2*D)) * ‖Real.exp (Real.log 2 * r)‖ at h
  rw [hexp, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (pow_nonneg (by norm_num) _)] at h
  have hp : (r:ℝ)^s ≤ (2:ℝ)^r / (2*D) := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  have hv := (le_div_iff₀ (show 0 < 2*D by positivity)).mp hp
  have ht := bound r hr
  have qpos : 0 < (2:ℝ)^r := by positivity
  nlinarith

set_option maxHeartbeats 600000 in
theorem refutation : ¬ (type_of% @OMA.S_mo_436184.main.{u}) := by
  intro proposed
  obtain ⟨K,k,hK,hk,h⟩ := @proposed (Vert.{u}) _ infinite_vert gens gens_generate
  apply exponential_contradiction (8 * K * (10:ℝ)^k) (2*k+1) (by positivity)
  intro r hr
  let x : ℝ := r
  let A : Finset Vert.{u} := candidate r
  let B : Set Vert.{u} := outerBoundary graph A
  let R : ℕ := width r * (2 * width r + 1)
  have hcard : (length r : ℝ) * (2:ℝ)^length r ≤ 2 * (A.card : ℝ) := by
    exact_mod_cast candidate_size.{u} r hr
  have hB : (B.ncard : ℝ) ≤ (width r + (2:ℝ)) * (2:ℝ)^length r := by
    exact_mod_cast boundary_size.{u} r
  have hR : (inradius graph A : ℝ) ≤ R := by
    exact_mod_cast radius_bound.{u} r hr
  have hRpow : (inradius graph A : ℝ)^k ≤ (R:ℝ)^k :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hR hk.le
  have hA := h A (candidate_nonempty.{u} r hr) (infinite_complement.{u} r)
  have hAbound : (A.card : ℝ) ≤ K * (R:ℝ)^k * (((width r : ℝ) + 2) * (2:ℝ)^length r) := by
    refine hA.trans ?_
    change K * (inradius graph A : ℝ)^k * (B.ncard : ℝ) ≤ _
    gcongr
  have hlen : (length r : ℝ) ≤ 2*K*(R:ℝ)^k*(width r + (2:ℝ)) := by
    apply (mul_le_mul_iff_left₀ (show 0 < (2:ℝ)^length r by positivity)).mp
    calc
      _ ≤ 2 * (A.card:ℝ) := hcard
      _ ≤ 2 * (K * (R:ℝ)^k * (((width r : ℝ) + 2) * (2:ℝ)^length r)) :=
        mul_le_mul_of_nonneg_left hAbound (by norm_num)
      _ = _ := by ring
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (r : ℝ)
    exact_mod_cast (show 1 ≤ r from Nat.succ_le_of_lt hr)
  have hw : (width r : ℝ) = 2*x := by simp [width, x]
  have hR_le : (R:ℝ) ≤ 10*x^2 := by
    simp only [R, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hw]
    nlinarith
  have hW_le : (width r : ℝ)+2 ≤ 4*x := by rw [hw]; linarith
  have hpow : (R:ℝ)^k ≤ (10*x^2)^k :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hR_le hk.le
  have hbase : (2:ℝ)^r ≤ (length r : ℝ) := by
    simp only [length, count, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_mul_of_one_le_right (by positivity) (by rw [hw]; linarith)
  have heq : (10*x^2)^k = (10:ℝ)^k * x^(2*k) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg x), Real.rpow_mul (by positivity), Real.rpow_two]
  have hmul : x^(2*k+1) = x^(2*k)*x := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  calc
    (2:ℝ)^r ≤ (length r:ℝ) := hbase
    _ ≤ 2*K*(R:ℝ)^k*(width r + (2:ℝ)) := hlen
    _ ≤ 2*K*(10*x^2)^k*(4*x) := by gcongr
    _ = _ := by rw [heq, hmul]; ring

end Mo436184

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436184.main) := Mo436184.refutation
