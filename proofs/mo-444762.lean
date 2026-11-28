import OMAStatements.S_mo_444762
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
A coupled Fibonacci-block proof of both assertions in MO444762.
This is a distinct recursive map from the explicit permutation in MO444050,
though both use the source's Fibonacci interval index. We use Mathlib's
existing Fibonacci and finite-list permutation facts; no research-priority
or first-formalization claim is made.

Related Lean work by Tyler B. Hughes proves a different finite
Fibonacci-sum uniqueness theorem (Layman/Hajnal):
https://github.com/mathdiscoveries/fibonacci-sum-permutations/tree/3a59cef3f7b3d9052454f129a4fa46aba2431982
Its Challenge, Defs, Main and Solution files concern finite permutations
p with i+p(i) Fibonacci, not the present recursive a,b or modification
question. No code from that project is imported or reused here.

Write d(n)=b(n)-a(n). On the block n=F_(k+1)+s, its two image pieces are
F_k+b(s) and F_(k+1)+d(s). A simultaneous induction proves the complementary
partition of the d-images and that b permutes every finite Fibonacci prefix.
The exact source recursion is connected to these block identities below,
including bounds proving that all natural subtractions are nonnegative
subtractions in the original integer formula.

For the second question, interchange inputs8 and9 of b. These indices have
the same Fibonacci index and the same auxiliary value a=3. The modified
formula equals b composed with an explicitly constructed blockwise
involution, so it remains a permutation and differs from b.
-/

namespace OMA.S_mo_444762

private def natTransform (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let k := idx n
  let r := Nat.fib (k + 1)
  let s := n - r
  let t := idx s
  let u := c s
  let v := u - auxiliary s
  r + if s = 0 then 0 else
    (if k = t + 2 then v else 0) +
    (if k = t + 3 then Nat.fib (t + 1) + v else 0) +
    (if t + 3 < k then u else 0)



private def offset (n : ℕ) : ℕ := n - Nat.fib (idx n + 1)

private lemma arg_le_fib (k : ℕ) : k ≤ Nat.fib (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      have hrec : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        simpa only [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
      change k + 2 ≤ Nat.fib (k + 3)
      change k + 1 ≤ Nat.fib (k + 2) at ih
      omega

@[simp] private lemma idx_zero : idx 0 = 0 := rfl

private lemma idx_lower {n : ℕ} (hn : 0 < n) : Nat.fib (idx n + 1) ≤ n := by
  exact Nat.findGreatest_spec (P := fun k => Nat.fib (k + 1) ≤ n)
    (m := 0) (Nat.zero_le n) (by simpa using (show 1 ≤ n by omega))

private lemma idx_upper (n : ℕ) : n < Nat.fib (idx n + 2) := by
  by_contra hn
  have h : Nat.fib (idx n + 1 + 1) ≤ n := by
    simpa only [Nat.add_assoc] using (show Nat.fib (idx n + 2) ≤ n by omega)
  have hb : idx n + 1 ≤ n := (arg_le_fib (idx n + 1)).trans h
  have hm : idx n + 1 ≤ idx n := Nat.le_findGreatest hb h
  omega

private lemma idx_pos {n : ℕ} (hn : 0 < n) : 0 < idx n := by
  have h : 1 ≤ idx n := Nat.le_findGreatest (m := 1) (by omega) (by simpa using (show 1 ≤ n by omega))
  omega

private lemma idx_eq {n k : ℕ} (hl : Nat.fib (k + 1) ≤ n)
    (hu : n < Nat.fib (k + 2)) : idx n = k := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(arg_le_fib k).trans hl, fun _ => hl, ?_⟩
  intro m hkm _ hm
  have hmono := Nat.fib_mono (show k + 2 ≤ m + 1 by omega)
  omega


private lemma offset_lt {n : ℕ} (hn : 0 < n) : offset n < Nat.fib (idx n) := by
  have hl := idx_lower hn
  have hu := idx_upper n
  have hf := Nat.fib_add_two (n := idx n)
  unfold offset
  omega

private def difference (n : ℕ) : ℕ := permutation n - auxiliary n

@[simp] private lemma auxiliary_zero : auxiliary 0 = 0 := by rw [auxiliary]; simp
@[simp] private lemma permutation_zero : permutation 0 = 0 := by rw [permutation]; simp

private lemma auxiliary_le_fib (n : ℕ) : auxiliary n ≤ Nat.fib (idx n) := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [auxiliary]
    simp only [hn, ↓reduceDIte]
    split_ifs
    · exact Nat.fib_mono (Nat.sub_le _ _)
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _

private lemma auxiliary_le_input (n : ℕ) : auxiliary n ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · have ha := auxiliary_le_fib n
    have hl := idx_lower (Nat.pos_of_ne_zero hn)
    have hm := Nat.fib_le_fib_succ (n := idx n)
    omega

private lemma auxiliary_subtraction_safe {n : ℕ} (hn : 0 < n) :
    auxiliary ((n - Nat.fib (idx n)) - Nat.fib (idx n - 1)) ≤ Nat.fib (idx n) := by
  have hk := idx_pos hn
  have hf := Nat.fib_add_one (n := idx n) (by omega)
  have he : (n - Nat.fib (idx n)) - Nat.fib (idx n - 1) = offset n := by
    unfold offset
    omega
  rw [he]
  exact (auxiliary_le_input _).trans (Nat.le_of_lt (offset_lt hn))

private lemma permutation_ge_base {n : ℕ} (hn : 0 < n) :
    Nat.fib (idx n + 1) ≤ permutation n := by
  rw [permutation]
  simp only [Nat.ne_of_gt hn, ↓reduceDIte]
  omega

private lemma auxiliary_le_permutation (n : ℕ) : auxiliary n ≤ permutation n := by
  by_cases hn : n = 0
  · simp [hn]
  · have ha := auxiliary_le_fib n
    have hp := permutation_ge_base (Nat.pos_of_ne_zero hn)
    have hm := Nat.fib_le_fib_succ (n := idx n)
    omega

private lemma block_index {k s : ℕ} (_hk : 0 < k) (hs : s < Nat.fib k) :
    idx (Nat.fib (k + 1) + s) = k := by
  apply idx_eq
  · omega
  · rw [Nat.fib_add_two]
    omega

private lemma idx_lt_of_lt {n k : ℕ} (hn : 0 < n) (hk : n < Nat.fib (k + 1)) : idx n < k := by
  have hl := idx_lower hn
  by_contra h
  have hm := Nat.fib_mono (show k + 1 ≤ idx n + 1 by omega)
  omega

private lemma permutation_block_form {k s : ℕ} (hk : 0 < k) (hs : s < Nat.fib k) :
    permutation (Nat.fib (k + 1) + s) = Nat.fib (k + 1) +
      if s = 0 then 0 else
        (if k = idx s + 2 then difference s else 0) +
        (if k = idx s + 3 then Nat.fib (idx s + 1) + difference s else 0) +
        (if idx s + 3 < k then permutation s else 0) := by
  have hp : 0 < Nat.fib (k + 1) + s := by
    have hf := Nat.fib_pos.mpr (show 0 < k + 1 by omega)
    omega
  rw [permutation]
  simp only [Nat.ne_of_gt hp, ↓reduceDIte, block_index hk hs, Nat.add_sub_cancel_left,
    difference]

private lemma permutation_block (k s : ℕ) (hs : s < Nat.fib (k + 3)) :
    permutation (Nat.fib (k + 4) + s) = Nat.fib (k + 4) +
      if s < Nat.fib (k + 1) then permutation s else
      if s < Nat.fib (k + 2) then Nat.fib (k + 1) + difference s else difference s := by
  have hform := permutation_block_form (k := k + 3) (s := s) (by omega) hs
  change permutation (Nat.fib (k + 4) + s) = _ at hform
  rw [hform]
  by_cases h0 : s = 0
  · subst s
    have hp : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    simp [hp]
  have hs0 : 0 < s := by omega
  simp only [h0, ↓reduceIte]
  by_cases h1 : s < Nat.fib (k + 1)
  · have hi := idx_lt_of_lt hs0 h1
    have ha : k + 3 ≠ idx s + 2 := by omega
    have hc : idx s + 3 < k + 3 := by omega
    have hkne : k ≠ idx s := by omega
    simp [h1, ha, hc, hkne]
  · by_cases h2 : s < Nat.fib (k + 2)
    · have hi : idx s = k := idx_eq (by omega) h2
      simp [h1, h2, hi]
    · have hi : idx s = k + 1 := by
        apply idx_eq
        · change Nat.fib (k + 2) ≤ s
          omega
        · change s < Nat.fib (k + 3)
          exact hs
      simp [h1, h2, hi]

private lemma auxiliary_block (k s : ℕ) (hs : s < Nat.fib (k + 2)) :
    auxiliary (Nat.fib (k + 3) + s) =
      if s < Nat.fib (k + 1) then
        if s < Nat.fib k then Nat.fib (k + 1) else Nat.fib (k + 2) - auxiliary s
      else 0 := by
  have hp : 0 < Nat.fib (k + 3) + s := by
    have hf := Nat.fib_pos.mpr (show 0 < k + 3 by omega)
    omega
  have hi : idx (Nat.fib (k + 3) + s) = k + 2 :=
    block_index (by omega) hs
  have hf : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    simpa only [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
  have hg := Nat.fib_add_two (n := k)
  have hsub : Nat.fib (k + 3) + s - Nat.fib (k + 2) = Nat.fib (k + 1) + s := by
    omega
  have hidx : k + 2 - 1 = k + 1 := by omega
  rw [auxiliary]
  simp only [Nat.ne_of_gt hp, ↓reduceDIte, hi]
  rw [hsub, hidx]
  have h1 : (Nat.fib (k + 1) + s < 2 * Nat.fib (k + 1)) ↔ s < Nat.fib (k + 1) := by omega
  have h2 : (Nat.fib (k + 1) + s < Nat.fib (k + 2)) ↔ s < Nat.fib k := by omega
  simp only [h1, h2, Nat.add_sub_cancel_left]

private lemma difference_block (k s : ℕ) (hs : s < Nat.fib (k + 2)) :
    difference (Nat.fib (k + 3) + s) =
      if s < Nat.fib (k + 1) then Nat.fib (k + 2) + permutation s
      else Nat.fib (k + 3) + difference s := by
  cases k with
  | zero =>
    have hs0 : s = 0 := by norm_num at hs; omega
    subst s
    norm_num [difference, permutation, auxiliary, idx, Nat.findGreatest, Nat.fib_add_two]
  | succ k =>
    change s < Nat.fib (k + 3) at hs
    change difference (Nat.fib (k + 4) + s) =
      if s < Nat.fib (k + 2) then Nat.fib (k + 3) + permutation s
      else Nat.fib (k + 4) + difference s
    have ha := auxiliary_block (k + 1) s hs
    change auxiliary (Nat.fib (k + 4) + s) =
      if s < Nat.fib (k + 2) then
        if s < Nat.fib (k + 1) then Nat.fib (k + 2) else Nat.fib (k + 3) - auxiliary s
      else 0 at ha
    unfold difference
    rw [permutation_block k s hs, ha]
    have hf : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
      simpa only [Nat.add_assoc] using Nat.fib_add_two (n := k + 2)
    have hg : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      simpa only [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
    have hmono : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := by
      simpa only [Nat.add_assoc] using Nat.fib_le_fib_succ (n := k + 1)
    have hap := auxiliary_le_permutation s
    have has := auxiliary_le_input s
    unfold difference at *
    by_cases h1 : s < Nat.fib (k + 1)
    · have h2 : s < Nat.fib (k + 2) := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · by_cases h2 : s < Nat.fib (k + 2)
      · simp only [h1, h2, ↓reduceIte]
        omega
      · simp only [h1, h2, ↓reduceIte, Nat.sub_zero]


private def swap89 : ℕ ≃ ℕ := Equiv.swap 8 9

@[simp] private lemma swap89_zero : swap89 0 = 0 := by decide
@[simp] private lemma swap89_eight : swap89 8 = 9 := by decide
@[simp] private lemma swap89_nine : swap89 9 = 8 := by decide

private lemma swap89_involutive (n : ℕ) : swap89 (swap89 n) = n := by
  exact Equiv.swap_apply_self 8 9 n

private lemma swap89_other {n : ℕ} (h8 : n ≠ 8) (h9 : n ≠ 9) : swap89 n = n := by
  exact Equiv.swap_apply_of_ne_of_ne h8 h9

private lemma idx_swap89 (n : ℕ) : idx (swap89 n) = idx n := by
  by_cases h8 : n = 8
  · subst n
    rw [swap89_eight]
    norm_num [idx, Nat.findGreatest, Nat.fib_add_two]
  · by_cases h9 : n = 9
    · subst n
      rw [swap89_nine]
      norm_num [idx, Nat.findGreatest, Nat.fib_add_two]
    · rw [swap89_other h8 h9]

private lemma auxiliary_swap89 (n : ℕ) : auxiliary (swap89 n) = auxiliary n := by
  by_cases h8 : n = 8
  · subst n
    rw [swap89_eight]
    norm_num [auxiliary, idx, Nat.findGreatest, Nat.fib_add_two]
  · by_cases h9 : n = 9
    · subst n
      rw [swap89_nine]
      norm_num [auxiliary, idx, Nat.findGreatest, Nat.fib_add_two]
    · rw [swap89_other h8 h9]

private lemma swap89_eq_zero (n : ℕ) : swap89 n = 0 ↔ n = 0 := by
  have h : swap89 n = swap89 0 ↔ n = 0 := swap89.injective.eq_iff
  simpa using h

private lemma swap89_lt_fib {k n : ℕ} (hn : n < Nat.fib k) : swap89 n < Nat.fib k := by
  by_cases h0 : n = 0
  · simpa [h0] using hn
  · have hl := idx_lower (show 0 < n by omega)
    have hk : idx n + 2 ≤ k := by
      by_contra h
      have hm := Nat.fib_mono (show k ≤ idx n + 1 by omega)
      omega
    have hu := idx_upper (swap89 n)
    rw [idx_swap89] at hu
    exact hu.trans_le (Nat.fib_mono hk)

private def reshuffle (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.fib (idx n + 1) + swap89 (offset n)

@[simp] private lemma reshuffle_zero : reshuffle 0 = 0 := by simp [reshuffle]

private lemma reshuffle_pos {n : ℕ} (hn : 0 < n) : 0 < reshuffle n := by
  have hf : 0 < Nat.fib (idx n + 1) := Nat.fib_pos.mpr (by omega)
  simp only [reshuffle, Nat.ne_of_gt hn, ↓reduceIte]
  omega

private lemma idx_reshuffle {n : ℕ} (hn : 0 < n) : idx (reshuffle n) = idx n := by
  simp only [reshuffle, Nat.ne_of_gt hn, ↓reduceIte]
  exact block_index (idx_pos hn) (swap89_lt_fib (offset_lt hn))

private lemma offset_reshuffle {n : ℕ} (hn : 0 < n) :
    offset (reshuffle n) = swap89 (offset n) := by
  unfold offset
  rw [idx_reshuffle hn]
  simp [reshuffle, Nat.ne_of_gt hn, offset]

private lemma reshuffle_involutive (n : ℕ) : reshuffle (reshuffle n) = n := by
  by_cases h0 : n = 0
  · simp [h0]
  · have hn : 0 < n := by omega
    have hr := reshuffle_pos hn
    rw [reshuffle, if_neg (Nat.ne_of_gt hr), idx_reshuffle hn, offset_reshuffle hn,
      swap89_involutive]
    have hl := idx_lower hn
    unfold offset
    omega

private lemma reshuffle_bijective : Function.Bijective reshuffle :=
  ⟨Function.LeftInverse.injective reshuffle_involutive,
    Function.RightInverse.surjective reshuffle_involutive⟩

private def alternative (n : ℕ) : ℕ := permutation (swap89 n)

private lemma alternative_safe (n : ℕ) : auxiliary n ≤ alternative n := by
  have h := auxiliary_le_permutation (swap89 n)
  rw [auxiliary_swap89] at h
  exact h

private lemma transformed_alternative (n : ℕ) : natTransform alternative n = permutation (reshuffle n) := by
  by_cases h0 : n = 0
  · simp [h0, natTransform]
  · have hn : 0 < n := by omega
    have hs := swap89_lt_fib (offset_lt hn)
    rw [reshuffle, if_neg h0, permutation_block_form (idx_pos hn) hs]
    simp only [natTransform, h0, ↓reduceIte, alternative, difference, idx_swap89,
      auxiliary_swap89, swap89_eq_zero, offset]

private theorem alternative_exists (hb : Function.Bijective permutation) :
    ∃ c : ℕ → ℕ, Function.Bijective c ∧ c ≠ permutation ∧
      (∀ n : ℕ, auxiliary n ≤ c n) ∧ Function.Bijective (natTransform c) := by
  refine ⟨alternative, hb.comp swap89.bijective, ?_, alternative_safe, ?_⟩
  · intro he
    have h := congrFun he 8
    have heq : (9 : ℕ) = 8 := hb.1 (by simpa [alternative] using h)
    omega
  · have he : natTransform alternative = permutation ∘ reshuffle := by
      funext n
      exact transformed_alternative n
    rw [he]
    exact hb.comp reshuffle_bijective


open Nat List

private def bPrefix (b : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range (fib k)).map b

private def block (d : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range' (fib (k + 1)) (fib k)).map d

private def shift (c : ℕ) (l : List ℕ) : List ℕ := l.map (c + ·)

private lemma shift_append (c : ℕ) (l m : List ℕ) :
    shift c (l ++ m) = shift c l ++ shift c m := by simp [shift]

private lemma shift_shift (c e : ℕ) (l : List ℕ) :
    shift c (shift e l) = shift (c + e) l := by
  simp [shift, List.map_map, Function.comp_def, Nat.add_assoc]

private lemma shift_range (c n : ℕ) : shift c (List.range n) = List.range' c n := by
  simp [shift, List.range'_eq_map_range]

private lemma shift_range' (c s n : ℕ) :
    shift c (List.range' s n) = List.range' (c + s) n := by
  exact List.map_add_range' s n 1

private lemma split_range (s n : ℕ) :
    List.range (s + n) = List.range s ++ List.range' s n := by
  rw [List.range_add, List.range'_eq_map_range]

private lemma block_rec (b d : ℕ → ℕ)
    (hd : ∀ k s, s < fib (k + 2) →
      d (fib (k + 3) + s) =
        if s < fib (k + 1) then fib (k + 2) + b s else fib (k + 3) + d s)
    (k : ℕ) :
    block d (k + 2) = shift (fib (k + 2)) (bPrefix b (k + 1)) ++
      shift (fib (k + 3)) (block d k) := by
  unfold block bPrefix shift
  rw [List.range'_eq_map_range, List.map_map]
  have hmap : (List.range (fib (k + 2))).map (fun s => d (fib (k + 3) + s)) =
      (List.range (fib (k + 2))).map
        (fun s => if s < fib (k + 1) then fib (k + 2) + b s else fib (k + 3) + d s) := by
    apply List.map_congr_left
    intro s hs
    exact hd k s (List.mem_range.mp hs)
  change (List.range (fib (k + 2))).map (fun s => d (fib (k + 3) + s)) = _
  have hrange : List.range (fib (k + 2)) =
      List.range (fib (k + 1)) ++ List.range' (fib (k + 1)) (fib k) := by
    rw [fib_add_two, Nat.add_comm (fib k), split_range]
  rw [hmap, hrange, List.map_append]
  congr 1
  · rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    simp [List.mem_range.mp hs]
  · rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    have hs' : fib (k + 1) ≤ s := by
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hs
      omega
    simp [Nat.not_lt.mpr hs']

private lemma range_split_three (k : ℕ) :
    List.range (fib (k + 3)) = List.range (fib (k + 1)) ++
      List.range' (fib (k + 1)) (fib k) ++
      List.range' (fib (k + 2)) (fib (k + 1)) := by
  have h2 : fib (k + 2) = fib (k + 1) + fib k := by
    rw [fib_add_two, Nat.add_comm]
  have h3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := by
    simpa [Nat.add_assoc] using (fib_add_two (n := k + 1)).trans (Nat.add_comm _ _)
  have hr2 : List.range (fib (k + 2)) = List.range (fib (k + 1)) ++
      List.range' (fib (k + 1)) (fib k) := by rw [h2, split_range]
  calc
    _ = List.range (fib (k + 2)) ++ List.range' (fib (k + 2)) (fib (k + 1)) := by
      rw [h3, split_range]
    _ = _ := by rw [hr2]

private lemma bblock_rec (b d : ℕ → ℕ)
    (hb : ∀ k s, s < fib (k + 3) →
      b (fib (k + 4) + s) = fib (k + 4) +
        (if s < fib (k + 1) then b s
         else if s < fib (k + 2) then fib (k + 1) + d s else d s))
    (k : ℕ) :
    (List.range' (fib (k + 4)) (fib (k + 3))).map b =
      shift (fib (k + 4))
        (bPrefix b (k + 1) ++ shift (fib (k + 1)) (block d k) ++ block d (k + 1)) := by
  have h1 : (List.range (fib (k + 3))).map (fun s => b (fib (k + 4) + s)) =
      shift (fib (k + 4)) ((List.range (fib (k + 3))).map
        (fun s => if s < fib (k + 1) then b s
          else if s < fib (k + 2) then fib (k + 1) + d s else d s)) := by
    rw [shift, List.map_map]
    apply List.map_congr_left
    intro s hs
    exact hb k s (List.mem_range.mp hs)
  rw [List.range'_eq_map_range, List.map_map]
  change (List.range (fib (k + 3))).map (fun s => b (fib (k + 4) + s)) = _
  rw [h1]
  congr 1
  rw [range_split_three, List.map_append, List.map_append]
  unfold bPrefix block shift
  simp only [List.map_map]
  congr 1
  · congr 1
    · apply List.map_congr_left
      intro s hs
      simp [List.mem_range.mp hs]
    · apply List.map_congr_left
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hs
      have hlow : ¬ fib (k + 1) + i < fib (k + 1) := by omega
      have hupp : fib (k + 1) + i < fib (k + 2) := by
        have hf := fib_add_two (n := k)
        omega
      simp [hlow, hupp]
  · apply List.map_congr_left
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hs
    have hlow : ¬ fib (k + 2) + i < fib (k + 1) := by
      have hf := fib_add_two (n := k)
      omega
    have hupp : ¬ fib (k + 2) + i < fib (k + 2) := by omega
    simp [hlow, hupp]

private lemma shift_perm (c : ℕ) {l m : List ℕ} (h : l.Perm m) :
    (shift c l).Perm (shift c m) := h.map _

private lemma partition_step (b d : ℕ → ℕ)
    (hd : ∀ k s, s < fib (k + 2) →
      d (fib (k + 3) + s) =
        if s < fib (k + 1) then fib (k + 2) + b s else fib (k + 3) + d s)
    (k : ℕ)
    (hp : (bPrefix b (k + 1)).Perm (List.range (fib (k + 1))))
    (hq : (block d (k + 1) ++ shift (fib (k + 1)) (block d k)).Perm
      (List.range' (fib (k + 1)) (fib (k + 2)))) :
    (block d (k + 2) ++ shift (fib (k + 2)) (block d (k + 1))).Perm
      (List.range' (fib (k + 2)) (fib (k + 3))) := by
  have hf : fib (k + 3) = fib (k + 2) + fib (k + 1) := by
    simpa [Nat.add_assoc] using (fib_add_two (n := k + 1)).trans (Nat.add_comm _ _)
  rw [block_rec b d hd k]
  calc
    _ ~ shift (fib (k + 2)) (bPrefix b (k + 1)) ++
        (shift (fib (k + 2)) (block d (k + 1)) ++ shift (fib (k + 3)) (block d k)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := shift (fib (k + 3)) (block d k))
          (l₂ := shift (fib (k + 2)) (block d (k + 1)))).append_left
            (shift (fib (k + 2)) (bPrefix b (k + 1)))
    _ = shift (fib (k + 2)) (bPrefix b (k + 1)) ++
        shift (fib (k + 2)) (block d (k + 1) ++ shift (fib (k + 1)) (block d k)) := by
      rw [shift_append, shift_shift, hf]
    _ ~ List.range' (fib (k + 2)) (fib (k + 1)) ++
        List.range' (fib (k + 3)) (fib (k + 2)) := by
      apply List.Perm.append
      · simpa only [shift_range] using shift_perm (fib (k + 2)) hp
      · simpa only [shift_range', ← hf] using shift_perm (fib (k + 2)) hq
    _ = List.range' (fib (k + 2)) (fib (k + 3)) := by
      rw [hf, List.range'_append_1]
      congr 1
      omega

private lemma offset_perm (b d : ℕ → ℕ) (k : ℕ)
    (hp : (bPrefix b (k + 1)).Perm (List.range (fib (k + 1))))
    (hq : (block d (k + 1) ++ shift (fib (k + 1)) (block d k)).Perm
      (List.range' (fib (k + 1)) (fib (k + 2)))) :
    (bPrefix b (k + 1) ++ shift (fib (k + 1)) (block d k) ++ block d (k + 1)).Perm
      (List.range (fib (k + 3))) := by
  calc
    _ ~ bPrefix b (k + 1) ++ (block d (k + 1) ++ shift (fib (k + 1)) (block d k)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := shift (fib (k + 1)) (block d k))
          (l₂ := block d (k + 1))).append_left (bPrefix b (k + 1))
    _ ~ List.range (fib (k + 1)) ++ List.range' (fib (k + 1)) (fib (k + 2)) := hp.append hq
    _ = List.range (fib (k + 3)) := by
      rw [← split_range]
      congr 1
      exact (fib_add_two (n := k + 1)).symm

private lemma prefix_step (b d : ℕ → ℕ)
    (hb : ∀ k s, s < fib (k + 3) →
      b (fib (k + 4) + s) = fib (k + 4) +
        (if s < fib (k + 1) then b s
         else if s < fib (k + 2) then fib (k + 1) + d s else d s))
    (k : ℕ)
    (hprev : (bPrefix b (k + 4)).Perm (List.range (fib (k + 4))))
    (hp : (bPrefix b (k + 1)).Perm (List.range (fib (k + 1))))
    (hq : (block d (k + 1) ++ shift (fib (k + 1)) (block d k)).Perm
      (List.range' (fib (k + 1)) (fib (k + 2)))) :
    (bPrefix b (k + 5)).Perm (List.range (fib (k + 5))) := by
  have hrange : List.range (fib (k + 5)) =
      List.range (fib (k + 4)) ++ List.range' (fib (k + 4)) (fib (k + 3)) := by
    have hf : fib (k + 5) = fib (k + 4) + fib (k + 3) := by
      simpa [Nat.add_assoc] using (fib_add_two (n := k + 3)).trans (Nat.add_comm _ _)
    rw [hf, split_range]
  unfold bPrefix
  rw [hrange, List.map_append, bblock_rec b d hb k]
  apply hprev.append
  simpa only [shift_range] using shift_perm (fib (k + 4)) (offset_perm b d k hp hq)

private theorem invariants (b d : ℕ → ℕ)
    (hb0 : b 0 = 0) (hb1 : b 1 = 1) (hb2 : b 2 = 2) (hd1 : d 1 = 1)
    (hd : ∀ k s, s < fib (k + 2) →
      d (fib (k + 3) + s) =
        if s < fib (k + 1) then fib (k + 2) + b s else fib (k + 3) + d s)
    (hb : ∀ k s, s < fib (k + 3) →
      b (fib (k + 4) + s) = fib (k + 4) +
        (if s < fib (k + 1) then b s
         else if s < fib (k + 2) then fib (k + 1) + d s else d s)) :
    ∀ n, (block d (n + 1) ++ shift (fib (n + 1)) (block d n)).Perm
        (List.range' (fib (n + 1)) (fib (n + 2))) ∧
      (bPrefix b (n + 3)).Perm (List.range (fib (n + 3))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsmall : ∀ j, j < n + 3 → (bPrefix b j).Perm (List.range (fib j)) := by
      intro j hj
      rcases j with _ | _ | _ | j
      · change ([] : List ℕ).Perm []
        exact List.Perm.refl _
      · change [b 0].Perm [0]
        simp [hb0]
      · change [b 0].Perm [0]
        simp [hb0]
      · exact (ih j (by omega)).2
    have hq : (block d (n + 1) ++ shift (fib (n + 1)) (block d n)).Perm
        (List.range' (fib (n + 1)) (fib (n + 2))) := by
      cases n with
      | zero =>
        change [d 1].Perm [1]
        simp [hd1]
      | succ k =>
        simpa only [Nat.add_assoc] using partition_step b d hd k
          (hsmall (k + 1) (by omega)) (ih k (by omega)).1
    have hp : (bPrefix b (n + 3)).Perm (List.range (fib (n + 3))) := by
      rcases n with _ | _ | k
      · change [b 0, b 1].Perm [0, 1]
        simp [hb0, hb1]
      · change [b 0, b 1, b 2].Perm [0, 1, 2]
        simp [hb0, hb1, hb2]
      · simpa only [Nat.add_assoc] using prefix_step b d hb k
          (hsmall (k + 4) (by omega)) (hsmall (k + 1) (by omega)) (ih k (by omega)).1
    exact ⟨hq, hp⟩

private theorem prefix_permutation (b d : ℕ → ℕ)
    (hb0 : b 0 = 0) (hb1 : b 1 = 1) (hb2 : b 2 = 2) (hd1 : d 1 = 1)
    (hd : ∀ k s, s < fib (k + 2) →
      d (fib (k + 3) + s) =
        if s < fib (k + 1) then fib (k + 2) + b s else fib (k + 3) + d s)
    (hb : ∀ k s, s < fib (k + 3) →
      b (fib (k + 4) + s) = fib (k + 4) +
        (if s < fib (k + 1) then b s
         else if s < fib (k + 2) then fib (k + 1) + d s else d s)) :
    ∀ k, ((List.range (fib k)).map b).Perm (List.range (fib k)) := by
  intro k
  rcases k with _ | _ | _ | k
  · change ([] : List ℕ).Perm []
    exact List.Perm.refl _
  · change [b 0].Perm [0]
    simp [hb0]
  · change [b 0].Perm [0]
    simp [hb0]
  · exact (invariants b d hb0 hb1 hb2 hd1 hd hb k).2

private theorem bijective_of_blocks (b d : ℕ → ℕ)
    (hb0 : b 0 = 0) (hb1 : b 1 = 1) (hb2 : b 2 = 2) (hd1 : d 1 = 1)
    (hd : ∀ k s, s < fib (k + 2) →
      d (fib (k + 3) + s) =
        if s < fib (k + 1) then fib (k + 2) + b s else fib (k + 3) + d s)
    (hb : ∀ k s, s < fib (k + 3) →
      b (fib (k + 4) + s) = fib (k + 4) +
        (if s < fib (k + 1) then b s
         else if s < fib (k + 2) then fib (k + 1) + d s else d s)) :
    Function.Bijective b := by
  have hp := prefix_permutation b d hb0 hb1 hb2 hd1 hd hb
  constructor
  · intro m n hmn
    have hf := Nat.le_fib_self (n := m + n + 5) (by omega)
    have hm : m ∈ List.range (fib (m + n + 5)) := List.mem_range.mpr (by omega)
    have hn : n ∈ List.range (fib (m + n + 5)) := List.mem_range.mpr (by omega)
    have hnd : ((List.range (fib (m + n + 5))).map b).Nodup :=
      (hp (m + n + 5)).nodup_iff.mpr List.nodup_range
    exact List.inj_on_of_nodup_map hnd hm hn hmn
  · intro y
    have hf := Nat.le_fib_self (n := y + 5) (by omega)
    have hy : y ∈ List.range (fib (y + 5)) := List.mem_range.mpr (by omega)
    have hmem : y ∈ (List.range (fib (y + 5))).map b := (hp (y + 5)).mem_iff.mpr hy
    obtain ⟨n, _, hbn⟩ := List.mem_map.mp hmem
    exact ⟨n, hbn⟩


private theorem permutation_bijective : Function.Bijective permutation := by
  apply bijective_of_blocks permutation difference
  · exact permutation_zero
  · norm_num [permutation, auxiliary, idx, Nat.findGreatest, Nat.fib_add_two]
  · norm_num [permutation, auxiliary, idx, Nat.findGreatest, Nat.fib_add_two]
  · norm_num [difference, permutation, auxiliary, idx, Nat.findGreatest, Nat.fib_add_two]
  · exact difference_block
  · exact permutation_block


private lemma natTransform_cast (c : ℕ → ℕ) (hc : ∀ n : ℕ, auxiliary n ≤ c n) (n : ℕ) :
    (natTransform c n : ℤ) = transform c n := by
  have hsub (m : ℕ) : ((c m - auxiliary m : ℕ) : ℤ) = (c m : ℤ) - (auxiliary m : ℤ) :=
    Int.ofNat_sub (hc m)
  by_cases hn : n = 0
  · simp [natTransform, transform, hn]
  · unfold natTransform transform
    simp only [hn, ↓reduceIte]
    split_ifs <;> simp only [Nat.cast_add, Nat.cast_zero, hsub]

private theorem source_result : Function.Bijective permutation ∧
    ∃ c : ℕ → ℕ, Function.Bijective c ∧ c ≠ permutation ∧
      ∃ d : ℕ → ℕ, Function.Bijective d ∧ ∀ n : ℕ, (d n : ℤ) = transform c n := by
  refine ⟨permutation_bijective, ?_⟩
  obtain ⟨c, hc, hne, hsafe, ht⟩ := alternative_exists permutation_bijective
  exact ⟨c, hc, hne, natTransform c, ht, natTransform_cast c hsafe⟩

end OMA.S_mo_444762

theorem OMA.solution : type_of% @OMA.S_mo_444762.main :=
  OMA.S_mo_444762.source_result
