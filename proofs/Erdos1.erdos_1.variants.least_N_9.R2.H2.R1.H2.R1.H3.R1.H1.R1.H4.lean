import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @poyih

/- The rank-growth recurrence is the one used in @alanglinais7's Erdős 1
   certificate (PR #157863). The interval search below uses the exact offsets
   of the already fixed largest elements to constrain the residual ranks. -/
namespace ErdosOne159_150_151
open Finset

private def DistinctSums (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.sum id = T.sum id → S = T

private def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

private theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun S hS ↦ ?_
  rw [sum_insert (fun h => ha (mem_powerset.mp hS h)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(S.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(S.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

private theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

private theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

private def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

private theorem rank_count {A : Finset ℕ} (h : DistinctSums A) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    exact h S (mem_powerset.mp hs) T (mem_powerset.mp ht) (Int.ofNat_inj.mp he)
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

private theorem window {A : Finset ℕ} (h : DistinctSums A) (t : ℤ) (w : ℕ) :
    rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

private theorem rank_gap {A : Finset ℕ} (h : DistinctSums A) (x y : ℤ) :
    rank A x ≤ rank A y + (x-y).toNat := by
  by_cases hxy : x ≤ y
  · exact (rank_mono A hxy).trans (Nat.le_add_right _ _)
  · have hg := window h y (x-y).toNat
    have hx : y + ↑(x-y).toNat = x := by omega
    rwa [hx] at hg

private theorem exists_rank {A : Finset ℕ} (h : DistinctSums A)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (S : Finset ℕ) (hS : S ∈ A.powerset) : ((S.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hS)
    rw [sum_congr rfl (fun S hS => if_pos (he S hS))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℤ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

private def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | _ => 0

private def expand (n m : ℕ) : ℕ := (row n >>> (10*m)) % 1024

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

private theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i = n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

private def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => Nat.ble
    (expand (n+1) (i+j)) (expand n i + max i (expand n j))) (i+1)) (2^n+1)

private def monoCheck (n : ℕ) : Bool :=
  every (fun i => Nat.ble (expand n i) (expand n (i+1))) (2^n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowsChecked : every rowCheck 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem rowsMono : every monoCheck 8 = true := by decide +kernel

private theorem expand_mono (r : ℕ) (hr : r ≤ 7) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ 2^r) : expand r i ≤ expand r j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    · have hs := every_spec (every_spec rowsMono (i := r) (by omega)) (i := j) (by omega)
      exact (ih (by omega) (by omega)).trans (Nat.ble_eq.mp hs)

private theorem step_table (n : Fin 7) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact Nat.ble_eq.mp (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

private theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 7) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


private def total {n : ℕ} (f : Fin n → ℕ) : ℕ := (List.ofFn f).sum

private theorem total_le {f g : Fin n → ℕ} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  simpa only [total, Fin.sum_ofFn] using
    (sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => h i)

private theorem complement_le {f g : Fin n → ℕ} (h : ∀ i, f i ≤ g i) (i : Fin n) :
    total f - f i ≤ total g - g i := by
  simp only [total, Fin.sum_ofFn]
  have hf := sum_erase_add univ f (mem_univ i)
  have hg := sum_erase_add univ g (mem_univ i)
  have hle := sum_le_sum (s := (univ : Finset (Fin n)).erase i) fun j _ => h j
  omega

/-- Materialize this row so the numerical checker can reuse its entries. -/
private def freeze {n : ℕ} (f : Fin n → ℕ) : Fin n → ℕ :=
  let row := List.ofFn f
  fun i => row[i.val]?.getD 0

private theorem freeze_apply (f : Fin n → ℕ) (i : Fin n) : freeze f i = f i := by
  simp [freeze, List.getElem?_ofFn, i.isLt]

private theorem foldMax_le (l : List ℕ) (a b : ℕ) (ha : a ≤ b)
    (h : ∀ x ∈ l, x ≤ b) : l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih _ (max_le ha (h x (by simp))) fun y hy => h y (by simp [hy])

private structure RankTest (n : ℕ) where
  residual : ℕ
  width : ℕ
  cutoff : ℕ
  offsets : Fin n → ℕ
  windows : List ℕ
  first : Fin n

/-- A bound on the rank at `t + shift - s`, obtained from every rank in `lo`.
The first term uses the unit slope bound. The second applies rank growth at
one residual width and then uses the same slope bound. -/
private def raiseRank (p : RankTest n) (lo : Fin n → ℕ) (shift s : ℕ) : ℕ :=
  (List.ofFn (fun j =>
    max (lo j - (s - (shift + p.offsets j)))
      (expand p.residual (lo j) - (p.width + s - (shift + p.offsets j))))).foldl max 0


private def rankRow (p : RankTest n) (lo : Fin n → ℕ) : List (ℕ × ℕ × ℕ) :=
  List.ofFn fun j => (p.offsets j, lo j, expand p.residual (lo j))

private def raiseCached (width : ℕ) (row : List (ℕ × ℕ × ℕ)) (shift s : ℕ) : ℕ :=
  row.foldl
    (fun best (offset, current, grown) =>
      max best (max (current - (s - (shift + offset)))
        (grown - (width + s - (shift + offset))))) 0

private theorem raiseCached_eq (p : RankTest n) (lo : Fin n → ℕ) (shift s : ℕ) :
    raiseCached p.width (rankRow p lo) shift s = raiseRank p lo shift s := by
  let value := fun (offset, current, grown) =>
    max (current - (s - (shift + offset))) (grown - (p.width + s - (shift + offset)))
  have h : (rankRow p lo).map value =
      List.ofFn (fun j => max (lo j - (s - (shift + p.offsets j)))
        (expand p.residual (lo j) - (p.width + s - (shift + p.offsets j)))) := by
    simp [rankRow, value, List.map_ofFn, Function.comp_def]
  unfold raiseCached raiseRank
  rw [← h, List.foldl_map]

private def windowCount (p : RankTest n) (row : List (ℕ × ℕ × ℕ)) (shift : ℕ) : ℕ :=
  ((List.ofFn p.offsets).map (raiseCached p.width row shift)).sum

private theorem windowCount_eq (p : RankTest n) (lo : Fin n → ℕ) (shift : ℕ) :
    windowCount p (rankRow p lo) shift =
      total (fun j => raiseRank p lo shift (p.offsets j)) := by
  simp only [windowCount, total, List.map_ofFn, Function.comp_def, raiseCached_eq]

private theorem raiseRank_le {A : Finset ℕ} (p : RankTest n) (hA : DistinctSums A)
    (hcard : A.card = p.residual) (h8 : A.card ≤ 7) (hw : ∀ x ∈ A, x ≤ p.width)
    (t : ℤ) (lo : Fin n → ℕ) (hlo : ∀ j, lo j ≤ rank A (t - p.offsets j))
    (shift s : ℕ) : raiseRank p lo shift s ≤ rank A (t + shift - s) := by
  unfold raiseRank
  apply foldMax_le _ _ _ (Nat.zero_le _)
  intro z hz
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
  let x := t - (p.offsets j : ℤ)
  let y := t + (shift : ℤ) - (s : ℤ)
  have h0 : lo j ≤ rank A x := hlo j
  have h1 := rank_gap hA x y
  have h2 := rank_gap hA (x + p.width) y
  have he : expand p.residual (lo j) ≤ expand A.card (rank A x) := by
    rw [← hcard]
    exact expand_mono _ h8 _ _ h0 (rank_le A x)
  have h3 := he.trans (growth A p.width hw h8 x)
  have hg0 : (x-y).toNat = s - (shift+p.offsets j) := by dsimp [x,y]; omega
  have hg1 : (x+(p.width : ℤ)-y).toNat = p.width+s-(shift+p.offsets j) := by
    dsimp [x,y]; omega
  rw [hg0] at h1
  rw [hg1] at h2
  change _ ≤ rank A y
  exact max_le (by omega) (by omega)


private theorem rank_complement (A : Finset ℕ) (t : ℤ) :
    rank A t + rank A ((A.sum id : ℕ) - t - 1) = 2^A.card := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty, pow_zero]
    split_ifs <;> omega
  | @insert a A ha ih =>
    rw [sum_insert ha, id_eq, Nat.cast_add, card_insert_of_notMem ha, pow_succ]
    rw [rank_insert ha, rank_insert ha]
    have h₀ := ih t
    have h₁ := ih (t-(a:ℤ))
    have e₀ : (a:ℤ) + ↑(A.sum id : ℕ) - t - 1 - a = ↑(A.sum id : ℕ) - t - 1 := by ring
    have e₁ : (a:ℤ) + ↑(A.sum id : ℕ) - t - 1 = ↑(A.sum id : ℕ) - (t-a) - 1 := by ring
    rw [e₀,e₁]
    omega

private theorem rank_upper_step (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 7) (y : ℤ) :
    rank A y ≤ 2^A.card - expand A.card (2^A.card - rank A (y+w)) := by
  let z : ℤ := (A.sum id : ℕ) - (y+w) - 1
  have h₀ := rank_complement A (y+w)
  have h₁ := rank_complement A y
  have hdiff : 2^A.card - rank A (y+w) = rank A z := by
    change rank A (y+w) + rank A z = 2^A.card at h₀
    omega
  have hz : z+w = (A.sum id : ℕ) - y - 1 := by dsimp [z]; ring
  have hgrow := growth A w hw h8 z
  rw [hz, ← hdiff] at hgrow
  omega

private theorem foldMin_ge (l : List ℕ) (a b : ℕ) (hba : b ≤ a)
    (h : ∀ x ∈ l, b ≤ x) : b ≤ l.foldl min a := by
  induction l generalizing a with
  | nil => exact hba
  | cons x xs ih =>
    exact ih _ (le_min hba (h x (by simp))) fun y hy => h y (by simp [hy])

/-- A bound from above, using rank growth at the complementary cut. -/
private def fallRank (p : RankTest n) (hi : Fin n → ℕ) (s : ℕ) : ℕ :=
  let cap := 2^p.residual
  (List.ofFn (fun j =>
    min (hi j + (p.offsets j-s))
      (cap - expand p.residual (cap-(hi j + (p.width+p.offsets j-s)))))).foldl min cap

private theorem fallRank_ge {A : Finset ℕ} (p : RankTest n) (hA : DistinctSums A)
    (hcard : A.card = p.residual) (h8 : A.card ≤ 7) (hw : ∀ x ∈ A, x ≤ p.width)
    (t : ℤ) (hi : Fin n → ℕ) (hhi : ∀ j, rank A (t - p.offsets j) ≤ hi j)
    (s : ℕ) : rank A (t-s) ≤ fallRank p hi s := by
  unfold fallRank
  apply foldMin_ge
  · simpa only [hcard] using rank_le A (t-s)
  intro z hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  let x := t - (p.offsets j : ℤ)
  let y := t - (s : ℤ)
  have hj : rank A x ≤ hi j := hhi j
  have h₀ := rank_gap hA y x
  have h₁ := rank_gap hA (y+p.width) x
  have hg₀ : (y-x).toNat = p.offsets j-s := by dsimp [x,y]; omega
  have hg₁ : (y+(p.width:ℤ)-x).toNat = p.width+p.offsets j-s := by dsimp [x,y]; omega
  rw [hg₀] at h₀
  rw [hg₁] at h₁
  change rank A y ≤ _
  refine le_min (by omega) ?_
  have he := rank_upper_step A p.width hw h8 y
  rw [hcard] at he
  apply he.trans
  apply Nat.sub_le_sub_left
  apply expand_mono p.residual (hcard ▸ h8)
  · omega
  · exact Nat.sub_le _ _

private def lower (p : RankTest n) (lo hi : Fin n → ℕ) : Fin n → ℕ :=
  let hiTotal := total hi
  let entries := rankRow p lo
  freeze (fun j => max (raiseCached p.width entries 0 (p.offsets j))
    (p.cutoff - (hiTotal - hi j)))

private def upper (p : RankTest n) (lo hi : Fin n → ℕ) : Fin n → ℕ :=
  let loTotal := total lo
  freeze (fun j =>
    min (min (hi j) (p.cutoff - (loTotal - lo j))) (fallRank p hi (p.offsets j)))

private def update (f : Fin n → ℕ) (atIndex : Fin n) (a : ℕ) : Fin n → ℕ :=
  fun j => if j = atIndex then a else f j

/-- Split the widest surviving rank interval. A true result certifies that the
whole box is impossible. An exhausted search returns false. -/
private def closeBox (p : RankTest n) (fuel : ℕ) : (Fin n → ℕ) → (Fin n → ℕ) → Bool :=
  Nat.rec (motive := fun _ => (Fin n → ℕ) → (Fin n → ℕ) → Bool)
    (fun _ _ => false)
    (fun _ recur lo hi =>
      if total lo ≤ p.cutoff ∧ p.cutoff ≤ total hi then
        let l := lower p lo hi
        let u := upper p lo hi
        let entries := rankRow p l
        bif (List.finRange n).all (fun j => Nat.ble (l j) (u j)) &&
            p.windows.all (fun h => Nat.ble (windowCount p entries h)
              (p.cutoff+h)) then
          let j := (List.finRange n).foldl
            (fun best i => if u best - l best < u i - l i then i else best) p.first
          if l j < u j then
            let mid := (l j + u j) / 2
            recur l (update u j mid) && recur (update l j (mid+1)) u
          else false
        else true
      else true)
    fuel


private theorem closeBox_succ (p : RankTest n) (fuel : ℕ) (lo hi : Fin n → ℕ) :
    closeBox p (fuel+1) lo hi =
      (if total lo ≤ p.cutoff ∧ p.cutoff ≤ total hi then
        let l := lower p lo hi
        let u := upper p lo hi
        let entries := rankRow p l
        bif (List.finRange n).all (fun j => Nat.ble (l j) (u j)) &&
            p.windows.all (fun h => Nat.ble (windowCount p entries h) (p.cutoff+h)) then
          let j := (List.finRange n).foldl
            (fun best i => if u best - l best < u i - l i then i else best) p.first
          if l j < u j then
            let mid := (l j + u j) / 2
            closeBox p fuel l (update u j mid) && closeBox p fuel (update l j (mid+1)) u
          else false
        else true
      else true) := rfl

private theorem closeBox_false (p : RankTest n) (f : Fin n → ℕ) (hm : total f = p.cutoff)
    (hraise : ∀ lo : Fin n → ℕ, (∀ j, lo j ≤ f j) →
      (∀ j, raiseRank p lo 0 (p.offsets j) ≤ f j) ∧
      (∀ h ∈ p.windows, total (fun j => raiseRank p lo h (p.offsets j)) ≤ p.cutoff+h))
    (hfall : ∀ hi : Fin n → ℕ, (∀ j, f j ≤ hi j) →
      ∀ j, f j ≤ fallRank p hi (p.offsets j))
    (fuel : ℕ) (lo hi : Fin n → ℕ) (hlo : ∀ j, lo j ≤ f j) (hhi : ∀ j, f j ≤ hi j) :
    closeBox p fuel lo hi = false := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    have hs : total lo ≤ p.cutoff ∧ p.cutoff ≤ total hi :=
      ⟨hm ▸ total_le hlo, hm ▸ total_le hhi⟩
    have hl : ∀ j, lower p lo hi j ≤ f j := by
      intro j
      have h := complement_le hhi j
      rw [hm] at h
      simp only [lower, freeze_apply, raiseCached_eq, max_le_iff]
      exact ⟨(hraise lo hlo).1 j, by omega⟩
    have hu : ∀ j, f j ≤ upper p lo hi j := by
      intro j
      have h := complement_le hlo j
      have hfj : f j ≤ total f := by
        simp only [total, Fin.sum_ofFn]
        exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [hm] at h hfj
      simp only [upper, freeze_apply, le_min_iff]
      exact ⟨⟨hhi j, by omega⟩, hfall hi hhi j⟩
    have hlh : (List.finRange n).all (fun j => Nat.ble (lower p lo hi j) (upper p lo hi j)) = true := by
      simp only [List.all_eq_true, Nat.ble_eq]
      exact fun j _ => (hl j).trans (hu j)
    have hw : p.windows.all (fun h => Nat.ble
        (total (fun j => raiseRank p (lower p lo hi) h (p.offsets j))) (p.cutoff+h)) = true := by
      simp only [List.all_eq_true, Nat.ble_eq]
      exact (hraise _ hl).2
    simp only [closeBox_succ, if_pos hs, hlh, windowCount_eq, hw, Bool.true_and, Bool.cond_true]
    split
    · rename_i hlt
      let j := (List.finRange n).foldl
        (fun best i => if upper p lo hi best - lower p lo hi best <
          upper p lo hi i - lower p lo hi i then i else best) p.first
      let mid := (lower p lo hi j + upper p lo hi j)/2
      change (closeBox p fuel (lower p lo hi) (update (upper p lo hi) j mid) &&
        closeBox p fuel (update (lower p lo hi) j (mid+1)) (upper p lo hi)) = false
      by_cases h : f j ≤ mid
      · have hx : ∀ i, f i ≤ update (upper p lo hi) j mid i := by
          intro i
          by_cases e : i = j
          · subst i; simpa [update] using h
          · simpa [update,e] using hu i
        rw [ih _ _ hl hx, Bool.false_and]
      · have hx : ∀ i, update (lower p lo hi) j (mid+1) i ≤ f i := by
          intro i
          by_cases e : i = j
          · subst i; simp [update]; omega
          · simpa [update,e] using hl i
        rw [ih _ _ hx hu, Bool.and_false]
    · rfl

private def offsets : List ℕ → List ℕ
  | [] => [0]
  | a :: rest => let s := offsets rest; s ++ s.map (a + ·)

private theorem offsets_pos (xs : List ℕ) : 0 < (offsets xs).length := by
  induction xs with
  | nil => decide
  | cons a xs ih => simp only [offsets, List.length_append, List.length_map]; omega

private theorem split_rank (xs : List ℕ) (R : Finset ℕ) (hn : xs.Nodup)
    (hdis : Disjoint xs.toFinset R) (t : ℤ) :
    rank (xs.toFinset ∪ R) t = ((offsets xs).map (fun x : ℕ => rank R (t - (x : ℤ)))).sum := by
  induction xs generalizing t with
  | nil => simp [offsets]
  | cons a xs ih =>
    simp only [List.nodup_cons, List.toFinset_cons, disjoint_insert_left] at hn hdis
    rw [List.toFinset_cons, Finset.insert_union, rank_insert (by simpa [hn.1,hdis.1]),
      ih hn.2 hdis.2 t, ih hn.2 hdis.2 (t-a)]
    simp only [offsets, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    congr 1
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, Nat.cast_add]
    congr 1 <;> ring

private def config (r m w : ℕ) (xs hs : List ℕ) : RankTest (offsets xs).length :=
  ⟨r, w, m, (fun i => (offsets xs)[i.val]), hs, ⟨0, offsets_pos xs⟩⟩

private def rankCheck (r m w : ℕ) (xs hs : List ℕ) : Bool :=
  closeBox (config r m w xs hs) 84 (fun _ => 0) (fun _ => 2^r)

private theorem rankCheck_sound {A R : Finset ℕ} (hd : DistinctSums A) (xs hs : List ℕ)
    (hn : xs.Nodup) (hdis : Disjoint xs.toFinset R) (hA : xs.toFinset ∪ R = A)
    (r m w : ℕ) (hr : R.card = r) (h8 : r ≤ 7) (hm : m ≤ 2^A.card)
    (cert : rankCheck r m w xs hs = true) (hw : ∀ x ∈ R, x ≤ w) : False := by
  have hsub : R ⊆ A := hA ▸ subset_union_right
  have hR : DistinctSums R := fun S hS T hT h => hd S (hS.trans hsub) T (hT.trans hsub) h
  obtain ⟨t, ht⟩ := exists_rank hd hm
  let p := config r m w xs hs
  have hsplit (v : ℤ) : total (fun j => rank R (v - p.offsets j)) = rank A v := by
    change (List.ofFn (fun j : Fin (offsets xs).length => rank R (v - (offsets xs)[j.val]))).sum = _
    rw [List.ofFn_getElem_eq_map (offsets xs) (fun x : ℕ => rank R (v - (x : ℤ))),
      ← split_rank xs R hn hdis, hA]
  let f := fun j : Fin (offsets xs).length => rank R (t - p.offsets j)
  have hf : total f = p.cutoff := (hsplit t).trans ht
  have bound (lo : Fin (offsets xs).length → ℕ) (hlo : ∀ j, lo j ≤ f j)
      (s h : ℕ) : raiseRank p lo h s ≤ rank R (t + h - s) :=
    raiseRank_le p hR hr (by simpa [hr] using h8) hw t lo hlo h s
  have boxes := closeBox_false p f hf (fun lo hlo => by
    refine ⟨fun j => ?_, fun h _ => ?_⟩
    · simpa [f] using bound lo hlo (p.offsets j) 0
    · have hh := total_le (fun j => bound lo hlo (p.offsets j) h)
      rw [hsplit] at hh
      change _ ≤ m+h
      exact hh.trans (by simpa only [ht] using window hd t h))
    (fun hi hhi j => fallRank_ge p hR hr (by simpa [hr] using h8) hw t hi hhi (p.offsets j)) 84 (fun _ => 0) (fun _ => 2^r)
    (fun _ => Nat.zero_le _) (fun j => by simpa [hr] using rank_le R (t - p.offsets j))
  change rankCheck r m w xs hs = false at boxes
  exact Bool.noConfusion (cert.symm.trans boxes)


private def thirdFloor (_b : ℕ) : ℕ := 136
private def thirdCut (_b : ℕ) : ℕ := 195
private def thirdWindows : ℕ → List ℕ
  | 150 => [135, 159, 150]
  | 151 => [135, 159, 151]
  | _ => []
private def fourthData (b c : ℕ) : ℕ :=
  (if b = 150 then 0x81b781b880b580b784bf84c184c186bf86bd85be85be85bd86c886c6 else 0x80b280ba7fb17fb67fb983c083c084cb86bf86c985c885be85bd86c886c6) >>> (16*(c-thirdFloor b))
private def fourthFloor (b c : ℕ) : ℕ := (fourthData b c >>> 8) % 256
private def fourthCut (b c : ℕ) : ℕ := fourthData b c % 256
private def fourthWindows : ℕ → ℕ → List ℕ
  | 150, 136 => [150, 159, 136, 133]
  | 150, 137 => [150, 159, 137, 133]
  | 150, 138 => [150, 138, 159, 132]
  | 150, 139 => [150, 139, 159, 132]
  | 150, 140 => [150, 159, 140, 132]
  | 150, 141 => [150, 159, 142, 133, 141]
  | 150, 142 => [150, 142, 159, 133]
  | 150, 143 => [150, 143, 159, 131]
  | 150, 144 => [150, 144, 159, 131]
  | 150, 145 => [150, 145, 159, 131]
  | 150, 146 => [150, 127, 159]
  | 150, 147 => [150, 159, 127, 139]
  | 150, 148 => [150, 159, 128]
  | 150, 149 => [150, 128, 159]
  | 151, 136 => [159, 136, 151, 133]
  | 151, 137 => [159, 137, 151, 133]
  | 151, 138 => [151, 159, 138, 132]
  | 151, 139 => [151, 139, 159, 132]
  | 151, 140 => [151, 140, 159, 132]
  | 151, 141 => [151, 159, 141, 133]
  | 151, 142 => [151, 142, 159, 133]
  | 151, 143 => [151, 143, 159, 131]
  | 151, 144 => [151, 144, 159, 130]
  | 151, 145 => [145, 151, 159, 130]
  | 151, 146 => [151, 126, 159, 146]
  | 151, 147 => [151, 126, 159, 138]
  | 151, 148 => [151, 159, 126, 136]
  | 151, 149 => [151, 127, 159, 136]
  | 151, 150 => [151, 159, 127, 136]
  | _, _ => []
private theorem thirdCut_le (b : ℕ) : thirdCut b ≤ 512 :=
  show 195 ≤ 512 by decide

private theorem fourthCut_le (b c : ℕ) : fourthCut b c ≤ 512 :=
  (Nat.mod_lt _ (by decide : 0 < 256)).le.trans (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_136 :
    rankCheck 6 (fourthCut 150 136) (fourthFloor 150 136-1) [159,150,136]
      (fourthWindows 150 136) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_137 :
    rankCheck 6 (fourthCut 150 137) (fourthFloor 150 137-1) [159,150,137]
      (fourthWindows 150 137) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_138 :
    rankCheck 6 (fourthCut 150 138) (fourthFloor 150 138-1) [159,150,138]
      (fourthWindows 150 138) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_139 :
    rankCheck 6 (fourthCut 150 139) (fourthFloor 150 139-1) [159,150,139]
      (fourthWindows 150 139) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_140 :
    rankCheck 6 (fourthCut 150 140) (fourthFloor 150 140-1) [159,150,140]
      (fourthWindows 150 140) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_141 :
    rankCheck 6 (fourthCut 150 141) (fourthFloor 150 141-1) [159,150,141]
      (fourthWindows 150 141) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_142 :
    rankCheck 6 (fourthCut 150 142) (fourthFloor 150 142-1) [159,150,142]
      (fourthWindows 150 142) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_143 :
    rankCheck 6 (fourthCut 150 143) (fourthFloor 150 143-1) [159,150,143]
      (fourthWindows 150 143) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_144 :
    rankCheck 6 (fourthCut 150 144) (fourthFloor 150 144-1) [159,150,144]
      (fourthWindows 150 144) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_145 :
    rankCheck 6 (fourthCut 150 145) (fourthFloor 150 145-1) [159,150,145]
      (fourthWindows 150 145) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_146 :
    rankCheck 6 (fourthCut 150 146) (fourthFloor 150 146-1) [159,150,146]
      (fourthWindows 150 146) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_147 :
    rankCheck 6 (fourthCut 150 147) (fourthFloor 150 147-1) [159,150,147]
      (fourthWindows 150 147) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_148 :
    rankCheck 6 (fourthCut 150 148) (fourthFloor 150 148-1) [159,150,148]
      (fourthWindows 150 148) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_150_149 :
    rankCheck 6 (fourthCut 150 149) (fourthFloor 150 149-1) [159,150,149]
      (fourthWindows 150 149) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_136 :
    rankCheck 6 (fourthCut 151 136) (fourthFloor 151 136-1) [159,151,136]
      (fourthWindows 151 136) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_137 :
    rankCheck 6 (fourthCut 151 137) (fourthFloor 151 137-1) [159,151,137]
      (fourthWindows 151 137) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_138 :
    rankCheck 6 (fourthCut 151 138) (fourthFloor 151 138-1) [159,151,138]
      (fourthWindows 151 138) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_139 :
    rankCheck 6 (fourthCut 151 139) (fourthFloor 151 139-1) [159,151,139]
      (fourthWindows 151 139) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_140 :
    rankCheck 6 (fourthCut 151 140) (fourthFloor 151 140-1) [159,151,140]
      (fourthWindows 151 140) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_141 :
    rankCheck 6 (fourthCut 151 141) (fourthFloor 151 141-1) [159,151,141]
      (fourthWindows 151 141) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_142 :
    rankCheck 6 (fourthCut 151 142) (fourthFloor 151 142-1) [159,151,142]
      (fourthWindows 151 142) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_143 :
    rankCheck 6 (fourthCut 151 143) (fourthFloor 151 143-1) [159,151,143]
      (fourthWindows 151 143) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_144 :
    rankCheck 6 (fourthCut 151 144) (fourthFloor 151 144-1) [159,151,144]
      (fourthWindows 151 144) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_145 :
    rankCheck 6 (fourthCut 151 145) (fourthFloor 151 145-1) [159,151,145]
      (fourthWindows 151 145) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_146 :
    rankCheck 6 (fourthCut 151 146) (fourthFloor 151 146-1) [159,151,146]
      (fourthWindows 151 146) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_147 :
    rankCheck 6 (fourthCut 151 147) (fourthFloor 151 147-1) [159,151,147]
      (fourthWindows 151 147) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_148 :
    rankCheck 6 (fourthCut 151 148) (fourthFloor 151 148-1) [159,151,148]
      (fourthWindows 151 148) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_149 :
    rankCheck 6 (fourthCut 151 149) (fourthFloor 151 149-1) [159,151,149]
      (fourthWindows 151 149) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_151_150 :
    rankCheck 6 (fourthCut 151 150) (fourthFloor 151 150-1) [159,151,150]
      (fourthWindows 151 150) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedThird (b : ℕ) (hb : 150 ≤ b) (hB : b ≤ 151) :
    rankCheck 7 (thirdCut b) (thirdFloor b-1) [159,b] (thirdWindows b) = true := by
  interval_cases b <;> decide +kernel

private def sqSum (A : Finset ℕ) : ℕ := ∑ x ∈ A, x ^ 2

private def realSum (A : Finset ℕ) : ℝ := ∑ x ∈ A, (x : ℝ)

private def dev (A S : Finset ℕ) : ℝ := 2 * realSum S - realSum A

-- The paired square-deviation identity is adapted from the merged R2 reduction.
private theorem dev_sq_sum (A : Finset ℕ) :
    ∑ S ∈ A.powerset, dev A S ^ 2 = (2 : ℝ) ^ A.card * (sqSum A : ℝ) := by
  induction A using Finset.induction_on with
  | empty => simp [dev, realSum, sqSum]
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, ← sum_add_distrib]
    have hterm (S : Finset ℕ) (hS : S ∈ A.powerset) :
        dev (insert a A) S ^ 2 + dev (insert a A) (insert a S) ^ 2 =
          2 * dev A S ^ 2 + 2 * (a : ℝ) ^ 2 := by
      have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
      simp only [dev, realSum, sum_insert ha, sum_insert haS]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ih, sum_const, card_powerset]
    simp only [sqSum, sum_insert ha, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      nsmul_eq_mul, pow_succ]
    push_cast
    ring

private theorem intersection_union_left {P R S T : Finset ℕ}
    (hdis : Disjoint P R) (hS : S ⊆ P) (hT : T ⊆ R) :
    (S ∪ T) ∩ P = S := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hp⟩
    · exact hx
    · exact (disjoint_left.mp hdis hp (hT hx)).elim
  · exact fun hx => ⟨Or.inl hx,hS hx⟩

private theorem union_sum_inj {P R : Finset ℕ} {K : Finset (Finset ℕ)}
    (hdis : Disjoint P R) (hK : K ⊆ P.powerset) (hd : DistinctSums (P ∪ R)) :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ST.1.sum id + ST.2.sum id)
      (↑(K ×ˢ R.powerset) : Set (Finset ℕ × Finset ℕ)) := by
  intro ST hST UV hUV heq
  obtain ⟨hS,hT⟩ := mem_product.mp hST
  obtain ⟨hU,hV⟩ := mem_product.mp hUV
  have hSP := mem_powerset.mp (hK hS)
  have hTR := mem_powerset.mp hT
  have hUP := mem_powerset.mp (hK hU)
  have hVR := mem_powerset.mp hV
  have he : ST.1 ∪ ST.2 = UV.1 ∪ UV.2 := by
    apply hd _ (union_subset_union hSP hTR) _ (union_subset_union hUP hVR)
    rw [sum_union (hdis.mono hSP hTR), sum_union (hdis.mono hUP hVR)]
    exact heq
  apply Prod.ext
  · simpa only [intersection_union_left hdis hSP hTR, intersection_union_left hdis hUP hVR]
      using congrArg (· ∩ P) he
  · rw [union_comm ST.1 ST.2, union_comm UV.1 UV.2] at he
    simpa only [intersection_union_left hdis.symm hTR hSP,
      intersection_union_left hdis.symm hVR hUP] using congrArg (· ∩ R) he

private theorem realSum_cast (P : Finset ℕ) : realSum P = (P.sum id : ℕ) := by
  simp [realSum, Nat.cast_sum]




/-- Weights in the table occur in mirror pairs about the center of the
translated prefix sums. The table records a nonnegative weight for each
distance from the center. -/
private def packingWeight (center table j : ℕ) : ℕ :=
  let dist := max (2*j-center) (center-2*j)
  32 * ((table >>> (14*(dist/2))) % 16384)

private def packingPenalty (L i : ℕ) : ℕ := (2*max (i-L) (L-i)-1)^2

private def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumUpTo f i + f i

private theorem sumUpTo_eq (f : ℕ → ℕ) (n : ℕ) :
    sumUpTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => simp [sumUpTo, sum_range_succ, ih]

private theorem offsets_weight (xs : List ℕ) (hn : xs.Nodup) (f : ℕ → ℕ) :
    ((offsets xs).map f).sum = ∑ S ∈ xs.toFinset.powerset, f (S.sum id) := by
  induction xs generalizing f with
  | nil => simp [offsets]
  | cons x xs ih =>
    obtain ⟨hxn,hn⟩ := List.nodup_cons.mp hn
    have hx : x ∉ xs.toFinset := by simpa using hxn
    rw [List.toFinset_cons, sum_powerset_insert hx]
    simp only [offsets, List.map_append, List.sum_append, List.map_map]
    rw [ih hn, ih hn]
    congr 1
    apply sum_congr rfl
    intro S hS
    simp only [sum_insert (fun h => hx (mem_powerset.mp hS h)), id_eq, Function.comp_def]

private theorem list_toFinset_sum (xs : List ℕ) (hn : xs.Nodup) :
    xs.toFinset.sum id = xs.sum := by
  simpa using List.sum_toFinset id hn

private theorem packing_square {x : ℝ} {m parity : ℕ} (hp : parity ≤ 1)
    (h : (m : ℝ) ≤ x ∨ (m : ℝ) ≤ -x) :
    (((2*m-1 : ℕ) : ℝ))^2 ≤ (2*x-parity)^2 := by
  cases m with
  | zero => simpa using sq_nonneg (2*x-(parity:ℝ))
  | succ m =>
    have he : 2*(m+1)-1 = 2*m+1 := by omega
    simp only [Nat.succ_eq_add_one, he, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] at h ⊢
    have hp' : (parity : ℝ) ≤ 1 := by exact_mod_cast hp
    have hp0 : 0 ≤ (parity : ℝ) := Nat.cast_nonneg _
    have hz : 0 ≤ 2*(m : ℝ)+1 := by positivity
    rcases h with h | h
    · have hle : 2*(m:ℝ)+1 ≤ 2*x-parity := by linarith
      exact pow_le_pow_left₀ hz hle 2
    · have hle : 2*(m:ℝ)+1 ≤ -(2*x-parity) := by linarith
      simpa only [neg_sq] using pow_le_pow_left₀ hz hle 2

/-- Base for packed nonnegative coefficients. Sixteen coefficients below
(2^{14}) sum to less than one digit, so there is no carry. -/
private def digitBase : ℕ := 2^18

private def digit (word i : ℕ) : ℕ := (word >>> (18*i)) % digitBase

private theorem digit_div (word i : ℕ) : digit word i = word / digitBase^i % digitBase := by
  simp only [digit, Nat.shiftRight_eq_div_pow, pow_mul, digitBase]

private theorem digit_zero (w : ℕ) : digit w 0 = w % digitBase := by
  simp [digit_div]

private theorem digit_succ (w i : ℕ) : digit w (i+1) = digit (w/digitBase) i := by
  simp only [digit_div, pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (digitBase^i) digitBase]

private theorem digit_shift (w i j : ℕ) : digit (w/digitBase^j) i = digit w (i+j) := by
  simp only [digit_div, Nat.div_div_eq_div_mul, pow_add]
  rw [Nat.mul_comm (digitBase^j) (digitBase^i)]

private theorem add_digits {a b : ℕ}
    (hs : ∀ i, digit a i + digit b i < digitBase) (i : ℕ) :
    digit (a+b) i = digit a i + digit b i := by
  induction i generalizing a b with
  | zero =>
    have h := hs 0
    simp only [digit_zero] at h ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have h := hs 0
    simp only [digit_zero] at h
    have eq : (a+b)/digitBase = a/digitBase+b/digitBase := by
      rw [Nat.add_div (by decide : 0 < digitBase), if_neg (not_le.mpr h), Nat.add_zero]
    simp only [digit_succ, eq]
    apply ih
    intro j
    simpa only [digit_succ] using hs (j+1)

private theorem list_sum_bound (f : ℕ → ℕ) (xs : List ℕ) (c : ℕ)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hx ht

private theorem stencil_digits (ws : List ℕ) (hlen : ws.length ≤ 16)
    (hcoeff : ∀ w ∈ ws, ∀ i, digit w i < 16384) :
    ∀ i : ℕ, digit ws.sum i = (ws.map (fun w => digit w i)).sum := by
  induction ws with
  | nil => simp [digit_div]
  | cons w ws ih =>
    have hlt : ws.length < 16 := by simp at hlen; omega
    have htail (z : ℕ) (hz : z ∈ ws) : ∀ j, digit z j < 16384 :=
      hcoeff z (by simp [hz])
    have hsumAll := ih hlt.le htail
    have hn (j : ℕ) : digit w j + digit ws.sum j < digitBase := by
      have ha := hcoeff w (by simp) j
      have hb := list_sum_bound (fun z => digit z j) ws 16384
        (fun z hz => (htail z hz j).le)
      rw [← hsumAll j] at hb
      norm_num [digitBase]
      omega
    intro i
    simp only [List.sum_cons, List.map_cons, add_digits hn, hsumAll]

private def wordOfWeights (center half start count : ℕ) : ℕ :=
  (sumUpTo (fun i => (packingWeight center half (start+i) / 32) * digitBase^i) count) *
    digitBase^start

private def stencil (xs : List ℕ) (word : ℕ) : ℕ :=
  ((offsets xs).map (fun j => word >>> (18*j))).sum

private theorem shift_lane (word j : ℕ) : word >>> (18*j) = word / digitBase^j := by
  simp only [Nat.shiftRight_eq_div_pow, pow_mul, digitBase]

private theorem stencil_spec (xs : List ℕ) (word i : ℕ) (hlen : (offsets xs).length ≤ 16)
    (hcoeff : ∀ j, digit word j < 16384) :
    digit (stencil xs word) i = ((offsets xs).map (fun j => digit word (i+j))).sum := by
  let ws := (offsets xs).map (fun j => word >>> (18*j))
  have hlen' : ws.length ≤ 16 := by simpa [ws] using hlen
  have hsmall (w : ℕ) (hw : w ∈ ws) (j : ℕ) : digit w j < 16384 := by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
    rw [shift_lane, digit_shift]
    exact hcoeff _
  change digit ws.sum i = _
  rw [stencil_digits ws hlen' hsmall i]
  simp only [ws, List.map_map, Function.comp_def, shift_lane, digit_shift]

private theorem digit_outside (word i width : ℕ) (hw : word < digitBase^width) (hi : width ≤ i) :
    digit word i = 0 := by
  have hmono : digitBase^width ≤ digitBase^i :=
    Nat.pow_le_pow_right (by decide : 0 < digitBase) hi
  simp [digit_div, Nat.div_eq_of_lt (hw.trans_le hmono)]

private def scaledDigit (word i : ℕ) : ℕ := 32 * digit word i

private def packingCheckPacked (xs : List ℕ) (k L level word need : ℕ) : Bool :=
  let C := 2*L+xs.sum
  let sumRows := stencil xs word
  Nat.ble (offsets xs).length 16 &&
    Nat.blt word (digitBase^(C+1)) &&
    every (fun i => Nat.blt (digit word i) 16384) (C+1) &&
    Nat.ble level ((2*L+1)^2) &&
    Nat.ble (2^k*need+sumUpTo (scaledDigit word) (C+1)) (2^k*level) &&
    every (fun i => Nat.ble level (packingPenalty L i + scaledDigit sumRows i)) (2*L+1)

private theorem sum_scaled_digits (f : ℕ → ℕ) (xs : List ℕ) :
    ((xs.map (fun j => 32*f j)).sum) = 32*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.mul_add]

private theorem packingCheckPacked_rows {xs : List ℕ} {k L level word need : ℕ}
    (cert : packingCheckPacked xs k L level word need = true) :
    level ≤ (2*L+1)^2 ∧
      2^k*need + sumUpTo (scaledDigit word) (2*L+xs.sum+1) ≤ 2^k*level ∧
      ∀ i ≤ 2*L, level ≤ packingPenalty L i +
        ((offsets xs).map (fun j => scaledDigit word (i+j))).sum := by
  simp only [packingCheckPacked, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at cert
  obtain ⟨⟨⟨⟨⟨hoffsets,hword⟩,hcoeff⟩,hlevel⟩,hcost⟩,hrows⟩ := cert
  refine ⟨hlevel,hcost,?_⟩
  intro i hi
  have hsmall (j : ℕ) : digit word j < 16384 := by
    by_cases h : j < 2*L+xs.sum+1
    · exact Nat.blt_eq.mp (every_spec hcoeff h)
    · rw [digit_outside word j (2*L+xs.sum+1) hword (by omega)]
      decide
  have hs := stencil_spec xs word i hoffsets hsmall
  have hrow := Nat.ble_eq.mp (every_spec hrows (show i < 2*L+1 by omega))
  unfold scaledDigit at hrow ⊢
  rw [sum_scaled_digits, ← hs]
  exact hrow

private theorem packing_sound {xs : List ℕ} {A R : Finset ℕ} {k L level need : ℕ} (weight : ℕ → ℕ)
    (hn : xs.Nodup) (hdis : Disjoint xs.toFinset R) (hA : xs.toFinset ∪ R = A)
    (hd : DistinctSums A) (hR : R.card = k)
    (hlevel : level ≤ (2*L+1)^2)
    (hcost : 2^k*need + sumUpTo weight (2*L+xs.sum+1) ≤ 2^k*level)
    (hrows : ∀ i ≤ 2*L, level ≤ packingPenalty L i +
      ((offsets xs).map (fun j => weight (i+j))).sum) :
    need ≤ sqSum R := by
  let P := xs.toFinset
  let C := 2*L+xs.sum
  let a : ℕ := (R.sum id)/2
  let p : ℕ := (R.sum id)%2
  let V (S : Finset ℕ) : ℤ := (S.sum id : ℕ) + (L : ℤ) - a
  let W (j : ℤ) : ℕ := if 0 ≤ j ∧ j ≤ C then weight j.toNat else 0
  have hP : P.sum id = xs.sum := list_toFinset_sum xs hn
  have hp : p ≤ 1 := by dsimp [p]; omega
  have ha : R.sum id = 2*a+p := by dsimp [a,p]; omega
  have hrow (S : Finset ℕ) (hS : S ∈ R.powerset) :
      (level : ℝ) ≤ dev R S ^ 2 + ∑ T ∈ P.powerset, (W ((T.sum id : ℕ) + V S) : ℝ) := by
    let x : ℝ := (V S : ℝ) - L
    have hdev : dev R S = 2*x-p := by
      have hCast : ((R.sum id : ℕ) : ℝ) = 2*(a:ℝ)+p := by exact_mod_cast ha
      rw [dev, realSum_cast, realSum_cast, hCast]
      dsimp only [x,V]
      push_cast
      ring
    by_cases hV : 0 ≤ V S ∧ V S ≤ 2*(L:ℤ)
    · let i := (V S).toNat
      have hi : (i : ℤ) = V S := Int.toNat_of_nonneg hV.1
      have hiR : (i : ℝ) = (V S : ℝ) := by exact_mod_cast hi
      have hile : i ≤ 2*L := by omega
      let d := max (i-L) (L-i)
      have hdi : (d : ℝ) ≤ x ∨ (d : ℝ) ≤ -x := by
        by_cases hib : i ≤ L
        · have he : d = L-i := by dsimp [d]; omega
          right
          change (d : ℝ) ≤ -((V S : ℝ)-L)
          rw [← hiR, neg_sub, he, Nat.cast_sub hib]
        · have hLi : L ≤ i := by omega
          have he : d = i-L := by dsimp [d]; omega
          left
          change (d : ℝ) ≤ (V S : ℝ)-L
          rw [← hiR, he, Nat.cast_sub hLi]
      have hsq := packing_square hp hdi
      rw [← hdev] at hsq
      have ht := hrows i hile
      rw [offsets_weight xs hn] at ht
      change level ≤ (2*d-1)^2 + ∑ T ∈ P.powerset, weight (i+T.sum id) at ht
      have hvalue (T : Finset ℕ) (hT : T ∈ P.powerset) :
          W ((T.sum id : ℕ) + V S) = weight (i+T.sum id) := by
        have hle : T.sum id ≤ xs.sum :=
          (sum_le_sum_of_subset (mem_powerset.mp hT)).trans (le_of_eq hP)
        have hr : ((i + T.sum id : ℕ) : ℤ) = (T.sum id : ℕ) + V S := by
          push_cast
          rw [hi, add_comm]
        have hpos : (0 : ℤ) ≤ (T.sum id : ℕ) + V S := by omega
        have htop : (T.sum id : ℕ) + V S ≤ (C : ℤ) := by dsimp [C]; omega
        have hz : 0 ≤ (T.sum id : ℕ) + V S ∧ (T.sum id : ℕ) + V S ≤ (C : ℤ) := ⟨hpos,htop⟩
        simp only [W, if_pos hz]
        rw [← hr, Int.toNat_natCast]
      have ht' :
          (level : ℝ) ≤ (((2*d-1 : ℕ) : ℝ))^2 +
            ∑ T ∈ P.powerset, (W ((T.sum id : ℕ) + V S) : ℝ) := by
        rw [sum_congr rfl (fun T hT => congrArg (fun n : ℕ => (n : ℝ)) (hvalue T hT))]
        exact_mod_cast ht
      exact ht'.trans (add_le_add hsq (le_refl _))
    · have hdi : ((L+1 : ℕ) : ℝ) ≤ x ∨ ((L+1 : ℕ) : ℝ) ≤ -x := by
        have hz : ((L+1 : ℕ) : ℤ) ≤ V S-L ∨ ((L+1 : ℕ) : ℤ) ≤ -(V S-L) := by omega
        dsimp only [x]
        exact_mod_cast hz
      have hsq := packing_square hp hdi
      have he : 2*(L+1)-1 = 2*L+1 := by omega
      rw [he, ← hdev] at hsq
      have hcap : (level : ℝ) ≤ (((2*L+1 : ℕ) : ℝ))^2 := by exact_mod_cast hlevel
      exact (hcap.trans hsq).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _))
  let key (ST : Finset ℕ × Finset ℕ) : ℤ := (ST.1.sum id : ℕ) + V ST.2
  let D := (P.powerset ×ˢ R.powerset).filter (fun ST => 0 ≤ key ST ∧ key ST ≤ C)
  have hinj : Set.InjOn (fun ST => (key ST).toNat) (D : Set (Finset ℕ × Finset ℕ)) := by
    intro ST hST UV hUV he
    obtain ⟨hST, hST'⟩ := mem_filter.mp hST
    obtain ⟨hUV, hUV'⟩ := mem_filter.mp hUV
    have he' : key ST = key UV := by
      change (key ST).toNat = (key UV).toNat at he
      exact (Int.toNat_of_nonneg hST'.1).symm.trans
        ((congrArg (fun n : ℕ => (n : ℤ)) he).trans (Int.toNat_of_nonneg hUV'.1))
    apply union_sum_inj hdis (Subset.rfl : P.powerset ⊆ P.powerset)
      (show DistinctSums (P ∪ R) from hA ▸ hd) hST hUV
    change ST.1.sum id + ST.2.sum id = UV.1.sum id + UV.2.sum id
    dsimp only [key, V] at he'
    omega
  have hW :
      (∑ S ∈ R.powerset, ∑ T ∈ P.powerset, (W ((T.sum id : ℕ) + V S) : ℝ)) ≤
        (sumUpTo weight (C+1) : ℝ) := by
    rw [sum_comm, ← sum_product (f := fun ST : Finset ℕ × Finset ℕ => (W (key ST) : ℝ))]
    change (∑ ST ∈ P.powerset ×ˢ R.powerset, (W (key ST) : ℝ)) ≤ _
    have ht (ST : Finset ℕ × Finset ℕ) :
        (W (key ST) : ℝ) = if 0 ≤ key ST ∧ key ST ≤ C then
          (weight (key ST).toNat : ℝ) else 0 := by
      unfold W
      split <;> simp
    simp_rw [ht]
    rw [← sum_filter]
    change (∑ ST ∈ D, (weight (key ST).toNat : ℝ)) ≤ _
    have himage :
        (∑ i ∈ D.image (fun ST => (key ST).toNat), (weight i : ℝ)) =
          ∑ ST ∈ D, (weight (key ST).toNat : ℝ) :=
      sum_image (f := fun i => (weight i : ℝ)) hinj
    rw [← himage]
    have hsub : D.image (fun ST => (key ST).toNat) ⊆ range (C+1) := by
      intro z hz
      obtain ⟨ST,hST,rfl⟩ := mem_image.mp hz
      have hST' : key ST ≤ (C : ℤ) := (mem_filter.mp hST).2.2
      exact mem_range.mpr (by omega)
    have hle := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => (weight i : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    have he : (∑ i ∈ range (C+1), (weight i : ℝ)) =
        (sumUpTo weight (C+1) : ℝ) := by
      rw [sumUpTo_eq, Nat.cast_sum]
    exact hle.trans (le_of_eq he)
  have hsum := sum_le_sum hrow
  rw [sum_const, card_powerset, nsmul_eq_mul, sum_add_distrib, dev_sq_sum, hR] at hsum
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hnum :
      (2:ℝ)^k*(need:ℝ)+(sumUpTo weight (C+1):ℝ) ≤ (2:ℝ)^k*(level:ℝ) := by
    exact_mod_cast hcost
  have hfinal : (2:ℝ)^k*(need:ℝ) ≤ (2:ℝ)^k*(sqSum R:ℝ) := by linarith only [hsum, hW, hnum]
  exact_mod_cast (le_of_mul_le_mul_left hfinal (by positivity : (0:ℝ) < 2^k))


private structure PackingWitness where
  level : ℕ
  half : ℕ
  need : ℕ
  start : ℕ
  count : ℕ

private def packingRow : ℕ → ℕ → List PackingWitness
  | 150, 136 => [ ⟨289290, 0x8402d017809602840be036410e053c17406981c207d0216089423d08e023f088c214083c1e7079c1ce07301b1068c1b106c41c4077c1e6088822d092c25909e829f0ac02ca0b542d40b102df0b482e00b702bf0b282c70b0c2da0b142d60b7c2fd0c042fc0ca03280d0c3450cd03420d343570d8c3590dac37b0df437c0df03920ee43d40fa040d1064447115847f11fc48d124847b1230477119446d10c04180fe43d90f483c40f483bb0f383d10f94409109444a118c48d13044da13f850e14c8541153055b153056b15bc57c163058f16b05be177c5e717ec61b18ac63c190064b19806601a1c689, 50596, 456, 268⟩,
    ⟨291316, 0xe0098034010c05b02180a502e80ef046412f054418006901ba07b4202082821a08fc24108d824508f8223081c20e08001d406e41b806d81a106c41cb077c1f1089425409c02aa0b7c2fe0c343200c6c3120c002f20b442ad0aa029d0a282890ac42c60b342f90ca43430d4837c0e7c38e0e0037f0e0036c0d303450cfc33d0cd83430dac38e0ec83cd102843e116848312984bb12e44a912a049911ec45010ac41d0ff83e30f543d70fa83e90fb0402106842410cc45c11c048012584b513004ca13844fe13f851714d05401530569160858e16485b8172c5d817dc610185462618e865619546711a0468d1a50693, 50377, 454, 273⟩ ]
  | 150, 137 => [ ⟨289703, 0xc000005002500e805501c409e02dc0e4042813d05e419b07041d407ec2140884228088c22d089422608441f607d81e307781ce07181c906f41cc07241de07d020808e42530a142a80b1c2d70b382d90b582eb0b642dc0b7c2cf0b342a00a7c29f0ab42cf0b703190cac34a0d4034f0d683550d8c3620d8836f0d8c3610d283590d7036f0df038a0eac3cf0ff0423113c46f11e847f120c489121048011f046c117844010ac4130ff43e80f983e30fdc3f4102441810b84361128462120049f12c84bb13684ed143c52514c8530150854b15a457f163c594169c5b3176c5f9183061f18c8644198c6731a1468e1a6468c, 50367, 453, 275⟩,
    ⟨289404, 0x19017007501f007c01dc09002b00af03380fc048813b051414a059c18706901b1070c1ea07f820b07fc1f407f820f08181fb07e020a086420e07c41e407c420c085c215087c232094c26909fc2940a942b10b242c90b082c40b202ca0b2c2c00b282cf0b382ec0c0830b0c6031b0cb43580d5c34c0d243530d9035d0d683760e0c3800de037d0e583ad0f203d40f543f1108043210ec439110445611884531114448114c443105840a107842710bc43a10c843e1120459117445e11ac47911f048712504a612e84c313384d3139c512148c521152055f15c458a16ac5c117345d917b8609188c635190c65c19bc660192c61d, 50078, 452, 278⟩,
    ⟨289238, 0x15007801a00b402f013c07101ac08803000e2048015405e41b00794235095c245094024d08c821407981c20670185064818706281ad0760209087c22e096026809d826c0978265093422208e423b089424509742630a1c2c00c103240cbc35a0db83980e9c3760d603360c642f80b082a60a2c2880a902d70bd031d0d783b20f883f5104042410744150fd43e80f603b00ed03d60f683ec1048435114446b12804b2128049c1270485120445810b44120ff43e70f983e20f6c3e6102442b115447b12d44dc141c52414d453c14ec53d153053a1508544152057f16785b8175c5f0186462c190c65f195465819c0673198865c, 49864, 453, 277⟩ ]
  | 150, 138 => [ ⟨286558, 0x5802900f0051019c079021c0ad03580fb049c148057817005f819b06f81dc081422708c421c083020407f81fd07d01e207501d407681e507c41f707f02080850234094826809f02840a0027c0a2428f0a5c2930a642980a742a10aac2b50b202d70b8c2f20bc42fb0c003140c9c3410d403610dac36a0dbc3770dd43710dc437a0e0037e0e343a40ec43c90f703f50fdc4061060435112446111b046a11844601180459111041f1060415107041c10a442d10b0423109042e112046611fc48a125c49f12bc4b613104ca134c4e8140c512147452f1534566161c5aa17385e517f06101894633193c65e19b86801a34695, 50341, 453, 275⟩,
    ⟨287632, 0x1700bc04f01ac0790224095026c0b603200d903f412a052c17206481a306ac1bf07481ef08102150874217082820b07ec1f007841d907541d907801f507f42070828216087823609442660a002930a882ab0ad42af0ab82a60aa02af0af02c90b5c2de0b982f00bfc3050c483170c803320d083540d983630d903600d8835f0da83740de43810e503a10ee03c70f603de0fac3fc1078438115446611a84621184458115044510e4424109842310c043910e443810d043c110845911ac47911f848d124449e12984b112d04b913484e513f0515148c533152855e160059d16d45d317ac60e18946471950652193c654196065e, 50072, 452, 278⟩,
    ⟨288185, 0x2c015007c05b02580cc03680e203ac11504f816c06381b1074c1d607641dc07601d107301cd07381cf073c1d107501e407d42050870233090823f08e0231089821d086822908e02460940258098427a0a482a90adc2c30b382d60b842f00be830b0c7031c0c7831f0ca032d0cb83220c483030c7833b0d5835c0d803630e283af0f483cc0f0c3bf0f403e10fd43ef0fa03e30fd440c108442a10c843710e443c110445811c048711e446e118847211fc486119443e105842910f4453112844010ec46d12844d513804e913d0505146053214d853d152c563160459f17045e3180c61a18b863e194466419d06891a746af, 49830, 454, 275⟩,
    ⟨289551, 0x1d00f004e01b809a02bc0af03100dd03d411f053018506ac1d8084c238092c25c095024108a421307881b4065c18105e018406fc1de07d421d08b424a092c25609a8255092423e08ec249090c247095c26e0a3c2ba0b542e90c783440d903820e4c3990da03430d0031f0bfc2d20abc2900a1c2a30b2830e0dd03c00f883ee0ff83fb0fc83e40f943dd0f303be0ec83b90f303f010c045711e848f12484a0127048711d046c11cc46d113041f107440d0fec3fb1010416106043911a447f12bc4d513a44f61408519145050f1460514143c534156457016445bd175c5f8185c63018dc633192864a194066a19e0674, 49607, 455, 274⟩,
    ⟨289201, 0x4c02b013804601940a902a40e403ac10404a412c058c16405a0193067c1a906801bb07401d107f81f507901f107901f707581de08141e3080c20107e01f007f021b0864217088823a092825709a827f0a042ae0b002c40b302bf0b942f50b982f90bb83120c783130cc031e0cb03360ce83360c6833c0d3433e0d2434d0d9c3660e103950df03960eb03bc0edc3bb0f983e9101c420108842110e4453115c4401124454113445a1138454114c46911e0469119847111b447c11b046b118446d11f0474122449812984b512d04cb13104ef1480526158c55915b857d16205b516d85e21820609187062218bc638194c68019e0664, 49347, 453, 279⟩ ]
  | 150, 139 => [ ⟨286061, 0x800c805a01cc07a021408602340aa038c0ff046412d04f414e05b41a107341cf07481d807841ef07b8205083420a07ec1ea07b41f007741ea07e01f307ac1f30868230092c263097025009742700a2c2950a6027d09982870ae42c10a602730a4c2c40b842eb0bec3230ca03200cf83750df435a0d043660df03890e4c3890de036e0e103950e183710dc837f0e703b00f584051068409100442d11b446c112843510fc45011584541144453115844b110445d119846f11c847f12084811208487121448d122c47d120448712904be13404df13bc4ff147c536155856c16305b9179461018d8647196c654194c6701a0c688, 50041, 452, 278⟩,
    ⟨285813, 0x5c012013c04e02780c903c410b04d01310588169063818d06181a406381aa06e81c106a41c207381e4075820c07e01fe07d820c07bc2100858215088422f089c23d092024e0948244090823b094024309982590a2429f0b582c40bcc2f70c2c3030cc03150c3c3030c4830a0c1c3250c9431a0c9034e0d0c3780e0c38e0e683af0e883b70eb43cf0f1c3c30f1c3d70f783db0fa03f40fe4406108c42110b4445116446311c446711bc45411ec47711c847c11dc45d11d046a1180457114c44010c445b117c48312304c413084dd13a052d14b855f154058515d058416845af16e05db17f060c18b865f1a1867f1a5c6b7, 49802, 454, 275⟩,
    ⟨286531, 0x2c00b00900220134064027c0c303f0123059819306f81dc0804209082421408081d706cc1b506741a9063819d06901b706f41de076c1ec080823309582640978238089822a08f42320908220089022609242600a642b40b502f30c843370d1835b0d583450cc432e0c3c30f0be82fa0b942f50bc43140c643330d203660e0c3960ec43c60f4c3e3101c3f40f983c10edc3aa0f0c3cd0fa83db0fc440c10d846312344a912bc4bf13004c41280492119845310dc436106441d105042510e844a1134470125c4af13404e013fc4ec13c04ff14ac52c14b451d150c54a15d45ad17505fb1880624192866f1a146961a18698, 49581, 454, 276⟩,
    ⟨289758, 0x24035014c09d02d40da03c4101045813004d415b0558174067c1aa078c1ee07dc21a085c22d08f821708801e906e419f063c193066419807341d907ec23d09542710a682a30acc2ac0a1025808b023308ac242095429c0b503020d1836b0e5439a0e303860da83440cb42ec0b002b30a902c20b942f60cf035d0e743df0f5c3ef0f903d40f843b00eb43a00e503a20e8c3ac0f6c40110d0471121c4ad13104cc12c8482119045111004351078416105c44b113045a11dc48312484ac12944ac127449912a84a012d84c3132c4f01424519153054415f85a216e45d717705d617945f3186462b18d064c19606861ab86ae, 49358, 455, 275⟩,
    ⟨288224, 0x20000000000002c01bc0bb03440e303bc122050c14f05701830624192062c185063c1a206c01cc07d41fb07cc1e007781dc07b41ea078c1cd07401d807981e707cc200081021908b823d091025509842810a3829a0a602ad0ae82cf0b782ea0b842e00bf831f0cac3250cc83390cd43220cb03270cb031f0ca833f0d4434c0d4c3660e043890e3c3a00e643930e4c3ae0ed83c10f4c402106843310d043c110044e115446711a8459112c44c118846411a0474122048d124448211f8476121848b121c485120047811c847d12384a512b84bd136450b14c8544153056615e459316a85b817285e417f061218a062718f866a1a646af, 49104, 452, 282⟩,
    ⟨290738, 0x1800a8040015406902500af03880f60468138051c159056016a059817305e018f06b41ae06f41c407741ec07f820a07ac1e2075c1d807481e607d81f907dc200082822108982340904246094025d09dc27c0a642ac0b042c10b302dd0b642e90bd83080c443110c943290cf433e0d343390cbc3290ca833d0cdc3500d3c35c0da437c0e643970ea03990e843a60eb83c10f243ea0fc4412107c42e10ec447115845411704551150457116c46e11e047811d047111e847b12204901214485122449b12884aa12c04ae127849912b84c513904fd144c52c14dc56515e459816b05c317485d1176c5e8181461418e065219ac671198c664, 48854, 453, 281⟩ ]
  | 150, 140 => [ ⟨292597, 0x8000001000a40660240088030c0ff047c15706001bd06e01aa06bc17604cc10802f80c7034810305ac1a0083c24109ac2a70ad02c70aa02a80aac2960bb42e80b202df09d824508741d606e419206081bd084827e0abc3070cc83620e2c3820e4836e0c743170c603210bc42b50ac02830a442a30ab02de0c943300e303fb10f4446120046b1220490123048511dc42f10cc3f70f643c30de43450d3435f0ed83e4108c47612104c413504b312cc48b111c4541110457108043d10c842c10b4412103043a10d84b5145459c17fc63f1a4c6b31a706a21994634175058f156855c159c5b016f8607188465a197c67f19fc67a, 49701, 453, 277⟩,
    ⟨284830, 0x7804e02ac0e2044410904c016406dc1d607241c0074c1d20700192062c164058c16d05f8152052016406ac1cd07b81f1085423209a426409b827009c0264093822b084c214086c21b0814203083024809d42a40ad42d70c2032c0cd43350cf434e0d6433b0c5c2f50bb030c0c3031a0bdc30f0c8c3580db43970e6c3be0f583f50f5c3c50f103e10f5c3a60e0035b0d8037f0e5c3a90e503cd0fd043e114c48812cc4de13c04fe13904e013744e8132c48d11c044c1108437112842f10c8442114c45a11cc4a013504e713a04c513284e9146853414f452f14d054d16105a016fc5f218f865e1a3c6b41b586d2, 49540, 456, 272⟩,
    ⟨290032, 0x20023012407002240a7035c0ff046814705f81a807301ee082821a085820507cc1df070c192057815f059c15405b019b07241e307ac220098426409b028d0a4c273096426809a824c085c20e08b823008b826a0a942c10b803020d283780d383520e203590c583230cb03200bc02db0c4c30f0b6030b0d7c3640dc83860f4c40f0fa83e210c441d0f583d10f183c00e683560df03a30e0c3b4102843611d8489129c4f413944c213744db12c049511ec48c11d044c1138452111c45811c449712c04bf13644f713dc50114044f013a44e413384e71444533154c57916bc5df17a861a195066419bc6951aac6bc1ae86b5, 49283, 455, 275⟩,
    ⟨287173, 0x400ac059019406201d80ab03cc0f9044412204d014b0568162059415a058818b069c1a0060819a06e01b706f01df07e01d3071c1e408141e407a420408281f9083c23c08681d5079824f09dc251091c26709f82920b583040b0427b0ab03010bc82b70afc2eb0b942db0c3c3360c2c2fb0cd43770dc03450d8437e0d5c34a0d803900da434c0e183a50e543850ea03dc0f083c5101c40c0f643e310b8452105c40c110044610644291138461115c46e12a4485118c48b12c04bf122447b12a44a1127c491121c478119048312cc4b512bc4a412c84f314705481530551154056216505c617445c117505ef1878631191063f196c66d, 49047, 452, 282⟩,
    ⟨289097, 0x2002a0198093027c0ad037011204bc1410554166056c14804ec147059017f066c1b307241dd07dc213086020f083c20107781c406f41bb06dc1c107681e3083022f08ac22808f826809e02780a0c2910a2827f0a1428e0aa02c90b382d40bc83220cd832f0d0834f0d0432b0cc43280c383070c503130c1432b0d843700e043a00eb83ab0ea83b20eec3bb0ea839d0e583b20f803f0101041f111c46811d847411a0466119c45f1120441115845a113844d119447811c048812c44bf12cc4a812a44ab129c4a3125448111dc48512d04e213e051014ec56815fc58e16b85c316f05ae16d85d317c0609187463719546741a20691, 48828, 454, 279⟩,
    ⟨287472, 0x18013007d02600b403400f3040410b04701370570176061c19506781b3072c1d907941df07301c707101cc07101d107501e507a01e307441bd07181d407501db07b41ff086c234093025e099c2730a4029e0a6c2a60ad02d10bc43080c843240cb833d0ccc3200c6c31c0c743270ce43300ca83330d0c33f0cf43400cf83360d183540d783630e303b70f143ca0f503d90f683e5101440f106c4341154463118c46d11ec47211f447d119c451116046d11d847c123c4981248490125047a1194479120448712204a512804a813144e413984e4142452014c053e155c56b164c5b817685f017c4609184462d18ec65a19b4676, 48606, 455, 278⟩,
    ⟨289646, 0x3804a01a008d02d80ca03740fc03f411e04d0138055416005f419a06c01d207701f507c41e0076c1d507341d607781e507901d607901e6077c1e7075c1ce072c1e007f820808a823f091c26709dc2840a642960aa82c10b3c2f50c3431d0ce43420d0c33a0cdc3360ca43260cc032c0cc033a0d1834b0d143420ce832f0cc83300d043560da038b0e903b40f383d90f9c3f50fe4405103041a10d445111b84881218482120447a11f847811b046b117446211d04871224484121c48211dc47a11f047d122049d12c44bd13184db13744ee143451514b8540155c57716405a8172c5d317d45fe182c617188062f192064d19cc67c, 48386, 455, 279⟩ ]
  | 150, 141 => [ ⟨300840, 0x17018408401c4034004401e012805c019c07902e00dc03e8100042c14b0598164057c175073c23a095024d089823a098c27d09cc25c098426609ec28009e42860a9429d0a80278094825b09d828d0a602900a0c27a0a182a00abc2d60b542c50ac82950bd43220cd83260c1c31a0c943230bfc2f40c8435d0df43670d8c3a50ff845e10483d50eec3e410a844510d043711844801260499122c4951248481113041d100c406106441b108842e107c42210483f40fd43e60fac3d40f5840711744b913fc51414cc55315c457f15e458c16f05ee181c5fd181863019686641928641198c6931ac86ae1a9c69f19a86361850612189c639, 49221, 452, 281⟩,
    ⟨283865, 0x1a002807e02c80b102dc0bf03e811804480e7049814804d013d052419b063c16a0674173064018706101c307741ab066019f07801cd06fc1e1084822307ac1eb083023b087c21c089c24f095024e0a082b60a7c29009d02a40a0826c0a5c2ae0a702ad0b242f20bb42e00b482eb0bc42f10c9035e0d4036f0e303ab0dc43460da43870e1436b0dbc3a10fb83a00e683cd0f0c3a10e083b20f703b90f7040a111841a0fb8425114c4451064411113c46e11f849512b84c512c447a12804b012b84a912cc49f12844891250495121c49911d4493121049813004bc13d44fe142453a150c59216b85d717bc5fc1858651187460518b4649, 48947, 452, 282⟩,
    ⟨283878, 0x3401e018408003000cc03d8130054c19006a01c0067419c064c19c05c016e04d814704d016c061819d065018e06a81c107c820208341fe07bc1e807c41f607a41d107641f80854235095826909b02900af82e60bf42f20b702db0b502b80aa82a409fc2720a842dc0bd43060cb43340d5c37d0e5c3970e0c3580d683710e003720d843470cac3320d7438d0e843bf0f203ec104841510584070fbc3df0f9c40310083f80fd43ff1074447119449312b04c6135450f14304f713844d612fc4a812ac481114843d10d844f118047511e048d12904c413ec50f146c510143852614e055315e057c16b85c518886581a4c6a61a7c6a2, 48772, 454, 279⟩,
    ⟨286678, 0x8405001c4085021408c02bc0f204fc14f057414304a816205c01890674174062c19606b81fc07e81eb07941da07441cc06d01a906e41b706ac1ce06c81d30840224097422f086c21c088c25f0968260099027d0ac42cd0be42db0bdc2f00b982ff0bb02fb0c983410ce83500c883180c803270d503470cc43130bf031d0d443900dd838c0da835d0ea43910ee03b40ee43d60f243dc0ff03fc10ac44210cc427108c44411f4498126c486119843b118c47211a447a1124477124c4aa13504c2130049f127c4ac126048b11c048012984a812f44c413b853a155057f15ec55315b457d16a05ce17085f317ec613194865e19d8678, 48548, 454, 280⟩,
    ⟨287452, 0x4403c019409002d80da03d810a047412e0508151058016905c818006701b807381d6077c1e707801df07681d0071c1c006cc1aa06b81c1075c1df079c1eb07d0200081c214088022c08e423e091825d0a282b40b402dc0ba02f70c243190c8431e0c6c31d0c5c3190c703300d143460d043380ce033e0d143400ccc31f0c903300cfc3520dbc38c0e7c3ac0ed43c80f783f210003fd0ff04071064431110845b11dc48211fc48111fc487121c48411cc460118046911cc47b122048f126449b126c49e12904a71298499123449712c84cf13a84fd144452a151856615fc59616bc5ba16fc5c517585f4184862e193066819ec67b, 48353, 455, 279⟩,
    ⟨289966, 0x21016c087029c0a702d80dc04a415b052412a048814e06781bd06e019b06841c707e021908201e507241c107381e707c81e707401b706d81e108041fa076c1bf0704203090424408c822109242830a942b80aac2ad0b3c2eb0c5c3320ce83340c983380d3c3580d543340c2c31e0d2836f0d9432e0c103150d103640d303270c383220d843940ec03a00e6c3b90f543ec1018418107c413108044911f849b1220463118848312b04b411f044d113c476129449f11c44551164474123c49d123047b121049512d04ca13504c412bc4c613d8526152c54814e855316405cc17685c616ec5c917d062718b862918a064719cc691, 48128, 456, 278⟩,
    ⟨291999, 0x5403e010c08202640b203800f1042813904d015605b0165062419706e01e607ec211085c1fa081c1f407d81ed07a81e507601d807c81d507941ee07441d606d41cb07a41e00850228093425209d827e0aa82a00b302e30b7431e0c4c3470d6836a0dbc36d0d2c3730cb834f0d2c3440d003450ce03430cc432d0cf030e0c943120cc43390d6837b0e943970f303d60f644060ffc44210bc44f11ac47812444aa12b04a91260481122447b124848911fc48311f045a11f044e11ec463113446b119047612944b113244d713144e7136c4f314905361598575162c5aa16dc5dd17c45f018145f2180c620187c654195466719e4671, 47912, 456, 279⟩ ]
  | 150, 142 => [ ⟨292507, 0x2402e009405601980500160063021007b02a40b702f80c103d0112055815a05dc17105e81b5078c22107f01f307b41de084c22e094023008381dd07542250974269097423109102780b4830a0ba82d30acc2ae0acc2ef0c482d40a3424a089c23f093424d08a41ef080022809c02ac0b0c2bd0a2c2e30c883830f0c3ca0f9c416115c48a11d444f10fc449118446611a8464114044b10b443b10b04140f783b30f0c3f30fdc3f80f383a90e3c3bd0fe8406105c402105443411bc4c512f84c112a84b0131c4e7144851813fc4dc12f84d613e852d1534528150454615d85b0178c5e317585df181861e194465d196c63d18ec66019c868d, 49019, 451, 284⟩,
    ⟨290102, 0x1002802200bc02700a002300bc05501cc0a6038c11304e814c05ac18c06a41d107881ed0818210085020807c41cc065818d060817e066c1a406981b006fc1e4081022e096c2710a782b70b002eb0bd42eb0b3c2c50b282cc0b642d20aa828809e8276099824a0908240095426e09a026609c427e0a582ba0bc03300d8839c0fbc44d12944c813504ca12bc49711e8471116845010fc4070f743b80e403730da83590d843820e8c3b00f143e20fc43f81064436114c47f129c4cc13c04fe1408506148c53714e853d14a050b14044ef13404a6120847a11c047611e447d12904cf13bc520153859817a8628196c67e1a846d21bf071f1cb4732, 48754, 451, 285⟩,
    ⟨285722, 0x1801b012c07702a80cf03f812204e815e06181a606f41b106b8199064818f05b8150051c144058016105fc189066c1bc073c1de07c81f708381f907ac1da07801e907f8211088423b09782890a982ce0ba02fc0bcc2f00b7c2ce0b202ab0a9c2880a2029e0a802aa0aa42b60b642f50ca034f0da03950e443a30e303920e343930e2c37f0e0038b0e843ba0f243da0fc0400103040e101c4020fc03e00f0c3b80ed83c20f143d10f6040710dc47c12784bc13644ef143c50e147851d147051213bc4cc12bc48e123447411ac476120849612944b112f84c413804dd13804fc145052c150455816485cf186c6611a806d11ba8706, 48546, 454, 280⟩,
    ⟨288660, 0x68045018008102b80c703940fc0448131055418006841a506e41cf07501c5068018f05f01800624174061419906c01cf07181cd07881fc085c21b0840203081820e08201f107c821508e826f0a7c2a90af82eb0bc82dd0b442c40b142e90c203130c483190c683040bc42ea0be430c0d0c36d0e143970e203680d5c32e0ce43460d1034e0dcc38f0ec43bf0f043bc0f78402107442810a842a10c442d103c3e40f50402106444211ac483129c4cd13044ab123849112704ba12a44ab12d44bf13004b712cc4be12f04d013444d2137c4ed139c4de13784ee13ac50e14c055516005ad17285e517fc62b192466019f86921a5c69e, 48304, 455, 279⟩,
    ⟨287398, 0x9c05601c0088025c0b8038410d048812804f8150059417c061019206801a406901ae07141c206c81b006c01c807701df071c1b207041cf07781ed078c1d607501e307c41fc086022c08ec25e0a1c2a60ab42ab0a7c28c0a6c2c00bb83060c343260cb83340d2834b0ce43280cb832e0c8c32a0ca831d0c903390d2c34e0d6035a0d383560d983730e083920eb03af0edc3ce0f783f5103c42810d443d115445d115444e114445d117c46f122448d125c49611fc4671194480124449e129849e128c4ae12d84b412a84a512704ab13084cb13604e413e851814bc54a1578571160458f16a85c4176c5e817dc61d191466f19cc662, 48062, 455, 280⟩,
    ⟨288706, 0x8405301a809c02700d1039c102047811f04c415e05cc17a05dc1a307181b2079c1f507501f007e41d8076c1d707741c007481d1072c1cc072c1c607481e207701e3080c1f1085421c0894248098028d0a482a30afc2d40bc030c0c3c3260ce033f0ce43540d283480cf43420d403410cfc3440c9c32e0ca83270ce43220cd032e0c7c3470d803690df038d0ee83be0f643f8100040a10bc4461150468117046d11f847f126c4a0126449411f448a11cc479120045b116846611a046911ec48a120448a12984a912bc4ba12e449b131c4fe13b05031508532159858b165c59316dc5c917645e717a05da184c631190c67519b8658, 47880, 456, 279⟩,
    ⟨291587, 0x34032014806802300b102dc0bf03b011e051415b059c16506201b607901f607c81ee07c01fc085021c07fc1e107b41f907c41ea07201b507381cd07401cd06b81b407941f207fc211087022d09342720a642ab0b002df0bf431c0cc432e0ce435e0db83730da83590d8836d0d843650d2c3300c9432f0c9c3220c783180c4832a0cec3400cac3440db03960ed43b80ed03db105c4461174454114847012084a113004b112704a1129c4a91290496121447011d0480117c448116845f118c46c119046611c048a12a04b813004cc13884ff1464533152855715ec5a316fc5b016f85e4182861a186460f1824630196866a1974658, 47667, 456, 280⟩,
    ⟨294429, 0x5c00000a803a015c07d028c0ca0398116052016406181af07541f5084822d08c024f0910252090c23308bc229081c1f807cc1dd07301c306b819a066019e067c18a06d41bc07681f00858234095c2840a9c2c30b843160ce434e0dbc38b0e383b70ea03b00e8c39e0e603840da835c0d4033c0ca03190c1c2f10bd42ee0bac2e00c2430f0c883440d9437f0eb43cf0fc840f10d046411e449512d44d413444f313a84ea137c4e113384b812a049c122447311a0459112443810c042610b841f112443f114047912444a913204eb141c523152c565161c5ad17505f017b8621188c63318d06391910647193865d194864f196065a, 47489, 457, 279⟩ ]
  | 150, 143 => [ ⟨281924, 0x34026010406001e009f02ac0bf031c0d803980f3042812204e015a05f419e07041db07cc204084821a08b422b093025c09a42800a442960a682960a4028709bc258092822e08a42350884227087821208602110840219088422c090824a099027009fc2930a742ad0af42d60bc43010c5c3340ce43520db437d0e703c00f483fc103842d1148453118c46e11a846e11e446f11dc46d11ac459110842c105c3f90f783be0ea83980e483950e743ab0ee43c80f603eb0fbc3f9103c41b10cc45811cc49a12ec4d513dc50b146c52f14c053e155056315ec59916b05c317505e017b85f517d460217f85f317c85e417885dd, 49431, 455, 275⟩,
    ⟨290959, 0x3000000000000000000000000000000000060004004001c01900d405401f40a603440ff04a8158061c1a707381e007d020908882350920254097025f098c26609902670994268099826909a827409e42860a3428d0a3828f0a2c2830a0827d09d426b0988259094c24b091824108f423d090024609482690a0029e0b0c2e50c203310d6c38b0edc3df100c42110ec45411a847c122849012384891220488120c47b11c445e113c43c10b8427106841210183fb0fb03e50f6c3d30f243bc0eb43a40e943ae0efc3d30fc4407109444311ac496131c4f3147c54915d05a817405f4183c62318b463818c86311890621186061318486121864620188c63218fc649, 49329, 446, 294⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨299555, 0x190098045015406301a807d02700b1032c0d00358100042c121050c144059c176064c1b507181e7081821c08b422b0894221088821d084c1f9078821608fc26909d826d09d82810a882b90ac02b10afc2c70ba830a0c483100be02d50b382b70a4c28709c426209f82810a5c2b40b4430b0c6032f0cdc35b0e143b00f403dd0ff4418112847411b847211a844c113843b10bc4191014408103041710644020ff83ff0fe83f50f8c3cc0f8441a10d044f1180463122c4ad12fc4c1127c49c129c4af13584e6140c50e1490538156055b1560569158457b16405a116d05c3178860c187864c197067d1a206931a3c68b19c066419b066a, 48551, 453, 282⟩,
    ⟨293659, 0x100dc077020009102d4100055815e059417606341c207381b7063016b069c1c1067016d056819f078c1d306c81aa078822208741f207801fa08742230838200087c2490a142a70a582b30bc43120ca431f0c3431b0c3c3020ba42c10a7828809d027c0a242960a4029b0b2c3030c7c3350d143590e3c3bf0f0c3bd0ec03ba0fd840c1008409102843b11d846d115443710e045710f44100f683a80ebc3ab0e583720d6c3860f583f91020427119c4af13e4508141852e155056d157453114a451e146451c13e04f013ac4eb13fc4eb138c4f613b84e513a84fe1444518148855016545d5184464a1a1c6ed1ce476d1da474e, 48337, 456, 277⟩,
    ⟨289231, 0x700e0089037411d055c18406701b3072c1e0076c1d907941be06e01ba061015c04a011504f8152060419f06781d4085c22908d423a089421b08982180838214086c21a081c21e09282650a8c2e30b942f60c503160c382ef0ba02ea0b9c2fc0bb82e80c203280cb43320d4c3760e903a60dac3340c803410d2c3230c2c3130cbc35f0df83900f2840410c0454116046c120046310e040f101c41810103db0f283d210004351120457122049c12c44c2132c4d8137c4e7137c4b912f04e3139050614b051b14bc524140c50113004a7127847212104ac12a44c6140053615d45d7185c6571a2869d1b346e61b8c709, 48053, 458, 274⟩,
    ⟨287655, 0x1d011805e02200ad03100d5040c12404f415905dc17d0610188062018205c817405f8181061c19c069c1b6072c1e9079c1df07601d507141bc07501d707481e5081820e0870236094c25f09b427c09f827709dc2910a882aa0ad82cd0b5c2e30bf831b0c9c32e0d283520d143410d083330ca832f0cac31d0c643210cd83510d9837c0e143850e303950e7439a0e803a70ec03c50f683f3103442d113046411a8469116c45811684561148451113844d116c46f1208491127c4ab12d84b312dc4c613004bd13284c612e44b312f84c713404dc13b04f413e4515146451b14ec558158c58316885b917505f6187864819a86811a10686, 47821, 455, 281⟩,
    ⟨287282, 0x1a00f007002880be03840fe043413c056816305ec18006301a806e01c9075c1d007941ec07bc1f107801dc07381c907541b806941a2065c1ad07201d807781eb07bc1f40804200081421c08b02510a0c29c0ae82cf0b9c30b0c7c33d0d4034d0d683500d1c3520d003400d3c3490d343510d1833c0c9831d0c403090c242fa0bf83160cec34e0d903870e4c3ac0f383de0ffc4161080442115445c11c447411dc48e12604b112cc4b0129c48211cc466115045f118045e11a046f11dc47f1230485123449b127c4a812a44a312c44ba13504f6140451d14c454715c0589166c5b016905c0176c5e5185c62a18ec66819a8686, 47614, 457, 278⟩,
    ⟨291407, 0x2402f012c06401e00a002f40dd03f41300524163061419c07001e808042040874223085020f086021108301f608141ef07501e1070c1b106901aa06b01a306b01ba071c1d8079c1f2085823609742710a782b80b5c30a0c9c33e0d403650d943740e0839a0e5c3890de836e0d8c36a0d0832e0c983140c402fe0be42fc0c0430d0cb030a0c8833e0d883830e643b00f3440b10d8450118047f123049812d04cd13344be130c4bb13004bb12b8493122847911d4468112c448110c44f112042f10fc451119049312984b512b44c713ac506146c53b155456716645c117405ed17dc5f218246151868623189463e193064d197466d, 47438, 457, 279⟩,
    ⟨294733, 0x700cc03300c0024003401000380210100066027c0bc03940f8045015605d019406b01bd07ec22209282580950254090824808b021408201f207e01e407681df070c1c506a018d064818e06a41ac06f81f30854245097c26f0a782b30b502eb0c143350d5838c0e7039a0ed43b70f103a80dc43710d6436e0db83410cec3230cac3240be02f20b5c2e30bbc2f60c9833b0dc83940e843c60f4c40710b4431115c46e12944cc13684f513cc4f913b44c912f84b212cc4ad122847c11e048111dc45910f0419106042b10b443810ec46212584aa13244d813d451b14c455115c05a317405fa188c62b190864b18e8632189862e190c647192462d18c061f, 47195, 452, 290⟩,
    ⟨296339, 0xa805800bc02200bc05b016005301e006a019007c02780ad02800c503b40fc042413a0634191069c1d9077c1f4083022308241eb089023d085c1f707cc203082420107a81c807081e107d81eb071c1e107fc20e0874224094025e09cc2900a4c2c30bb83020c5c3100cb435c0de036b0d543790ddc3700db437c0dc434f0d483530ccc3330d203410ca43160d3434d0cd034a0db437d0e183b80f603cc0fd0435110843f1130485120448e126c4a312e44a912e44af12384a512fc4a011c045d1200490122c47b117c46011ec492122c47311ec48e12f84d9134050414b053f155056216445a417205f217c860d188863818ac610189063818c05ee180062c18b862e, 46851, 450, 295⟩ ]
  | 150, 144 => [ ⟨277295, 0xc0044017005802800e8043018009403340e30424135058418806d81d207681de080421c08ec251096426c09a82660968269099c257092424a08ec22d08c822c0898238092823e08c021a08782150824204083c226084c205081820807e81fb084022609102640a142a80b202de0c103350dbc3950ee03d40fa440110304261078418104042510bc42a10b4427108c42010a442b10b8437112c43c10cc42410a4423104440c10103ff0f2439d0e1038b0e1c38a0e9c3bf0f283d50fc440f109444a11b848512904c113c851e14cc54915905751600590167c59a16505a116ac5af17245d5174c5d817cc5f817f4606, 49175, 456, 274⟩,
    ⟨285979, 0x15004001800a005d01ac09a03180d503c810e047014705c01a406a81c407e4204087823f0924240094024f09602720a142820a3c29b0a5c27109dc26f096824d094024a08d8249091424508f823b08e823308ac22e08b024708e424a095c261097c2750a1c28c0a802c80b782fb0c9034a0d9c38c0f043c60f8c4041050415112445d119446511ec46c11a046711c44551164454114c44e111043f10d842a10183e80f683c40ed83b50eb03b50e7c3bd0ebc3bd0f743ef0fcc41410c045011c04b013484fa14505321520565161857c163c5b316d05c617945ec17d4600180c60818046081820609186863218d464f, 49032, 457, 273⟩,
    ⟨292375, 0x14026004c02d003002c012004b01e0060021408a021c09d02bc0db03b414304b818905cc19406c81a9071c1b406e81ee0764208088c21b0908243094c27c092828409d42710a6c28c0a982a40a442b60a0c27e09c025709a42370914250090025f097026b09c826e0a4429a0ad02d50b642e60c642fa0d103210ca835d0cac36a0db03690f5038a0fcc3f6101443710d446911e4476126c491125c4971240458118441b10804030f503e50ec43cc0f283d010003c3100c3f2101442c103845d113046f127c484131849e13144c312d44e4136c526149857415f45b316b85bd18285ce17c05dd17585f416fc60217d8612190064b196c655193865d, 48661, 450, 288⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨301258, 0xa0030000000000000000140068033011005e02200b4033c0fc04541440560175064819d06841ac06ac1bf07141da07601f707ec21108cc255093823c08dc23d089c224086421a082821f08e825a09ac2780a442b40b182e60c0c31a0c783270d0c3380cbc30e0b802ab0a2827b0a102920abc2cc0c083240d243540d7835c0d8436b0e083a00f203dc0ff0409107842110e043e115446111f849d12e84aa12a048711944180f903c20e743890e4839f0ec03cb0fd4427111c463122c4b413884f714385211444515146851f1468525149c52e14e8553158857915f0580161859c167c5991640595163059e17005ea18406511a546e51c8874b1dc877a, 48068, 450, 290⟩,
    ⟨292732, 0x404a01e408d028c07502280c502f40ca03a40f0044813404ec14e04e4143057814705e818405bc19306341b407041c107701c4074c1c5074c1f60810209080c25f096826f0a402670a4028c0a942a10a082a209c428909d4251092c22e09dc26b09e82a30a882e10bd032e0c9c3190df834c0e2035a0d0437e0c803580d5c34d0e3833e0da037f0e403e50ef83fb0f883eb109040510bc4081094436112846210f844d10b0439112843910f83e6103c4190fcc4101024443115447512c04aa13584e01378504140c50a1430531143c50a14084f214104ea140452a14d8560158456315ec5a016485ba16dc5ba1810619184c61f18dc6731a586a6, 47724, 452, 287⟩,
    ⟨292786, 0x1c01700a4039014406a02240a002e80dc03e011404e815f062819f06ec1c707041c406ec19b06201670538124042c10303e40ff048013d05bc1af07b822e09d42ad0b6c3000c7c3240c883100bb42c60a8c27f092c22b08741fc07f0209082c21e08d825e09fc2aa0b9c30f0ce036b0e483b50f283dd0f683d30f043a50e0c35d0cd83200c102fc0bf430c0c9834d0de83b70fac4291170483128c4b312d44b4126c482117443a10303ef0f7c3c10ed83ba0ee83cb0f84407108044011fc4a5134050a14c855315d8594168059e165c57c157453a14684f113444b81280497128c4aa13284f4147854f161c5c517f062d19ac68f1aa46ce1b6c6df, 47556, 452, 288⟩,
    ⟨286626, 0x29014c092025c0bd03ac0fc046815206101b506901b507701df07741b806ac1b306b41a006881aa06b019a06d01df07d01c407381ca07081ba07081d607981d00790206086022708a424c09d826c09d829b0ad42c10b082e90c4831e0c4c33c0d6036a0db437c0e2837b0d283540d643480c982fd0c0030f0bfc3130cc432f0c883140d043610d303500dd03920ec83cf10004371140467123c4aa1284489120849b127447811e4478119c46011644831214460118c46e11e047511e4488124c48812584a913084c313244c813804e713b04ff14244f013e050c1558561159c59217245e51804617190c65119206481988678, 47358, 458, 277⟩,
    ⟨290925, 0xf0084039014007d029c0bf03f011d0504163067c1c407501ee081020a0830211089422108b821f088820b07e81f107701ca06d41a606b41930674186061018e06901cb07641f9083c21b08c825a0a0c2930b642ff0c7c33e0d303700df43970ea03a20e4c3920e0c37b0da435f0d383470ce03310c643090bbc2e10b602ea0bac3000c343320ce03550df83aa0f643f4103443b10f846212084a013004d613dc4f413ac4e913584c712d44af121c48311e8463116843c111c43610f444e112043d10d8447117047512784b813884fa1464537153856116285a916f45ca17d4608185061d18c063418e463f18f064118cc630, 47221, 458, 278⟩,
    ⟨295384, 0x90010000000000b405801c805200ec000013008b02e80c002d00aa035c10304c4155060c1b2072c1d0075020a08dc27e08d821007b81f6086423408281ed07501d507541e107641d907281b306a418b078820e08c4251097025409a027c0a582ae0b382f90c4c3340d403620de03a90de83670da83760dd03700dd43850dcc34c0cbc30a0cac3350d2832b0c482ca0bf03320df43900e503a40f3c3dc0f9c40d10d8459112445a11bc4a5136051e136c4a911a847c129c4d212e44a4125c493122447e122447b11b04661150422113c477124c48e126449713144e9143852914fc56d15e859716f85e1183064018ac620188c61d187462218bc64718fc635188c601, 46897, 450, 295⟩,
    ⟨296780, 0x5803c010001900e006001a808501d008c02340a202b00b402dc0b903200e0043812a0570176060c1be076c1f207b01f107e81f5081c211081420708301fc07c81ef08001e907501e707f01ed0828210082021908a8245095825909d42830a7c2a30b482f10b9c3090c9432e0d1034d0d743480d803660d643750db03690d383500d603490cdc3580d2c32d0d483620d5c3690db43950e483ac0f643d80fd840810bc444111447211e046811f4491123448a125848e124849d1290493120448c123c47912304a1126847c12844a71234497128449a12804c913a04ef145453214f855715e45a316e05be178c600187061e187c618181061618c4619179462c189c62f, 46546, 450, 296⟩,
    ⟨297670, 0xc402500b405f022806301f40a8026009e02900b703280c8034c0e603e0109047c128054417b060419707081e7073c1d807c01f607941e907ec20407cc1f208041f907dc208084020f086421108a024008c0239093026509a82720a0c2b30a782ab0b702e20b9c2f80c543250c903330d383400d2c34d0d783580d5034e0d6435e0d7035e0d683670da03620de83890dd43870e943b50eec3ce0fa84000ff4413110c43910f8455119446911a847711f047c11d0485121048711e847f122c4a1121c49412c04ba12cc4a313204c312904b213484cc137c4ea1410514146c538156c55c16245a516a45d617ac5df18185f4182c60c17fc62218cc60c1864643188c600, 46242, 451, 295⟩ ]
  | 150, 145 => [ ⟨278346, 0x2c013006402100e0051017c06902180ac03481050524196077821808cc23c08f0248096025e094825209b829b0acc2b40ab029f0a24276098824808ac20f0820213087021d08541ff078c1d207901fe07c01cd06b41a306bc1dd085823f0920247093426309cc28a0afc3100d603940f303f9105842810b84190fd83d90f8040510c045a11f8484116c41a0fe4407107042b10e844c1194488125047810c83e40ed039b0e443950ebc3d10f6c3d50f643e00f883d60f403d00fa4412112047012304a1131c4f2145052614f4553159056e15cc56a1560553159c58116785be1798608189863819006451944654, 48866, 458, 271⟩,
    ⟨284734, 0x40000000000000000000000000000000000000000000000000000000000000000000064039016c08102b00d803f0123052c16c06141a406d81ce07601e507cc21508c823a08e023908f024b09dc2a40ad02aa0a8c28e09d426d09c8271097c25208f021d084420807d81f7081821908bc245092c23808cc23408fc25809c42810a402930a702ba0b742e90c0c3310d303660e683c70f98405107441e109043e113845e11d84751190465119c461116c45e1168455116445a11084190fa83cf0f283cf0f703e20f503b80ea43ac0ec83cb0fa4404105842610cc4471160472120849812fc4e7140c51b150455815ac59216f85c4175c5f41810604184861318105fd18005fb17f86131898627, 48856, 440, 308⟩,
    ⟨292030, 0x5008802000b402700c802800200090000000004c02f016c09903080e003c0127055818306981d407c420b080021d0864223089c21c087823c090c25c095825e096c2700a6c2b00b182c50aac2a20a882a20a70271096423508982200860207084c20d08c024409b42880a742b40b2c2d70bfc3050c5430b0c082fa0c1031c0ccc3400d783760e803d7105c44b11d449212c84d0138c4e613304b81248477115843c10603f50f383be0ed03e40f983fa0fc03f40fec411107c42c10544110fec40110003fc0ff43fa105444c12084b41388502150c57616b45de181461d186460818245f017b45d3171c5c316d45c7174c5ec185c6321a146b21b706e4, 48456, 450, 289⟩,
    ⟨295430, 0x30010009803700dc02f00b403f01a4083024c0a10258089022c0bb03dc11d04d8141054815505881770618186061019a06f81dc080422808bc22b08ac25809d42820a0426609942710a2428409a424708dc24609b428309bc26309f82a70ad82c60b1c2bf0acc2b40b1c2c50ae02a50a702a50aa82b60b402ec0bfc3090cb43700e7c3b80f003d00f883f7105c41e1054400100441310a043c10c042310bc443116847111ec46d112443b113c44010a04000f703bb0f0c3e90fdc3f10f7c3f7109c461121849912b04cf13d0524151c54b14f452514b452d14c0539154c56f15e858e16b45d017505d317745df17985ea180062b19646791a3867b1988649, 48070, 449, 292⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨291777, 0x8c04b01b807f01fc08d02cc0d303700ce03000d6040412d04a410d03e810804bc14604fc127045813c05c418305ec162057017706dc1f907f01e007681e90878258099c24808a823909bc2a80ab0276090824609f02ab0a7026a091424e0a302c00ae028e0a002990b382f40bd82ea0b642df0c1031e0c983250c5c31f0d143740e3c3950e603980ecc3dd0fac3de0f283cb0f643d20f5c3d00ef83cb0f743e10fb4404108c43b111043e10cc44711844641120427109043611544641124430111848212fc4dc134c4c7135c50014ac53714644f613844f3149c54114e4522147453d15b058f162856c15b059d17705e5170859516485cf188063718a0609, 47449, 450, 292⟩,
    ⟨284482, 0x10016010007102680c803c411b04f815505c4166053813f047c10803d00e403f0115055c1b807d423b09602740a5c288098022d07a41aa058413503ec0c702e80ca044817507a82650b6432f0d7c3660d483020b2027508f0219084421c08dc26b0a502cc0c583660e603f4104842c10303bb0db83080a88272094425409e429a0b9c3490e483b80f804040ff44040fd43ec0fec3fa0fe43ee0f643af0ec83c00fa0416111446811f048a122448c120048b124c4bd13804f213e84fe134c4aa11c044110e0411101c40c107445212104c51434536159c58a166c5a015f0568151852014244fa13e050d14d0583174862019c06a51b146ce, 47244, 455, 283⟩,
    ⟨288105, 0x1401e011007101c408202b00e9044c121050416906981c007101da07a01bb06fc1f508341e707581dc07c020d08101dd070c1e306e41be07481ec06b0195067419e06741b807641f008a422f093827f0af828d0af82e80bec2cd0c803380ca03180d6437b0df035f0cd03710df83670d243970e103110aec3030c002f80c9432a0ca03090c383190d7c3890eec3d00fa03bf0f5842b115044411604ab12cc4ad12e84c912b04ae12684ac12cc49d1120458123448311704611194429108042a115446e123448612304ac13044c913944fc13ec4fa148054014e454f158458316885c217685f617f060e18bc64918fc6301908648, 47061, 457, 280⟩,
    ⟨293081, 0x20011c06001d4080020809d037c118052017106581be07d0220091426009d02810a0426b093823408c822508041ce063c16d05a016f05d815c056c17a067c1bd07ac202081421108e425909b02800a402b30b042e50c6c3410d203510da038e0ed43c90f783db0f283c60f083b30e283590cb031d0bd02c10a5c2990abc2bd0ae42cf0bac3030d4c3990efc3d80ff843a11f04a012944a312944b413144cc13384c112d84bb13644dc13604cd12f84a31238485122c47f116044510d4429108441e108841d10a445211b8491132050314d457116685b217345fc186462a18dc64018ec64a196465218e462f188861a187c625, 47024, 459, 277⟩,
    ⟨296271, 0x1d00a002c00dc04d01a00820234083020407a020c08e02640ab03540f3042c12004ec15b065c1d107dc21908c423f091824908cc21207fc1fd07941d607281c2071c1d407601cf074c1d107541ee082021308cc257099c2740a242880a502ac0ad02c50b682f70c4c3360d5035b0d9c3820e3038a0e3437c0da83700df43750da43560cd832a0c983160c283110c6432d0d2c3690df03a60f403f4104442b10ec44a119c47311f0490127c49e129c4a012204821230488122c48f123849b12b84ba12d04ad1288497123848a11d4461118846f122c4a812e84ca138450014a454f15fc5a6174c600185061f189c62718d063f18b461a17fc602184c6241860610, 46613, 451, 294⟩,
    ⟨298006, 0x34034010404d015405f023009e02dc0b902a409e029c0c303240d8037c0e803cc122056017e06801bd07781ee080821008401f907b01ed07a01eb07d820307e81f007f81fc07d420008242150840226090c24b094825d098426309d028f0aa42b30b382ea0bc430e0c9c3410cf033c0d243490d4c36a0dc83610d6c35d0d7835a0d603670d3c3400d483670dd436f0dec37b0df03940ef43d20f543ec100042010e446311cc4661194471120c48c124848c11e846e11f848b122048a121847e122c49e12fc4b712b44ab12ac4b813044ca13004ac12c44cb138c5021480533151c56816805c9178c5f517c85f117d46121898624185c60b183861618d86341878623, 46277, 451, 295⟩,
    ⟨298745, 0x58031011007101f8067020c0a8028809502840c6036c0d003300e203e40e7035c110056c16d059c191074c1ed07941e107a81ea07681da07ac1f307e81f407f0213082c201083021b087c22008b423a0924254093c25a09c827709b42710a682b90ad42c30bd43200c903110c9c34c0cf43230cd835c0d503390d5c37d0dac34b0d3836f0dac3510d6437e0e4437b0df83b20f083a90e783bf0fa03e40f9440810c844c1134460120c47d118c46511f847c119846f1218488120047d121c48b121048912704b8131c4c3132c4d513704da13184c613784ee13984ea146854b153455516285b216b85c317c45f517ac5f317f460e185460f188463418cc61b181c61f, 45979, 451, 296⟩,
    ⟨299206, 0x1f01b807101e408002a80c002d80ca028c0dd03580dd03940db03ec0f504b412d055414b058c1a507501dc06901eb07d01fb07e01ec071019807581fc07b81f308802240968265099c24008c4228091424a08fc24209642a80a9c29d0ad82ce0b6c2b50b9030f0b883040d143670d083320d243670d4c32c0c543340d2c35e0da43990e183710e343c30f0435e0d8c3ab0ed83c00f503ed0f883fc10b442010b840c105043f11e047411b048712a4496123c48311a44431150473118046312444d4131c4de13ec4d313ac4e213b04d512dc4cd13a8532148850e1444560152856716005b316b45bc17fc60817bc5e8177460b1844600186063a190c645186463c, 45726, 453, 293⟩ ]
  | 150, 146 => [ ⟨304251, 0x4c00000000000000000002c024011404a013405301e40a102940b802ac0d103bc10c04ec13a052416b06281af06e01b50644189061819a073c1d907c02080818217087022808a42190820200082c22a09c82c10c0c34d0dd83890e503810e043720d043120b1c28409b827a0ab82e20ca03660e5c3c20f60402106841710243be0dd433e0c8c33a0d743820e903c00f383d90fd03fb10143ef0e8c35a0c703040c9c3480df43b30f8441d116c49312e84cf13644c312a4478118c47311dc49812ec4c313344ce13804fd144852e14f8551158458216a85c1176c5e617e461a185c653197465b19a46751a206831990661197c66d199c65d198c65619cc66e, 49367, 446, 292⟩,
    ⟨305697, 0x5c000019c045022006f00f406200b80ad02300cd02b00be043c14b05b415f03e010703b012a05b818106f01da07241f407141e908101d706cc1b6070020d07d42220878238099024c095824d0a0c2c70ba831e0c643580dc83750f1c3720d6034c0ad42af09d425f0b842e80d2839a0eb43f510c840310b83b10e543770c903380d2c35b0e9c3b00f6c3e10ff03b30f183b90e683a20e003630e7834d0e6c3a20f3841e0fe8421115445e138c4e812b04b912344a4129c47112a84dd13cc4d912d04cf131851c152454e15c856615d45ad15d45db17745fb18305fd1888637196865d194c6121878634193868419f46c619986a818e06601974645, 49006, 449, 287⟩,
    ⟨285758, 0x6401e008c04b010806e0208097039c10b044814b053c15705fc16b057c16c05e41a2077c1d8081020507dc1f007941bc05e014204a812a04bc148054818c06981c207b41e3076c20307ac216091026e0b402f00c983600d8433d0ca43030bf42de0b702e80bb42da0b9c2e00ba42fa0b942f90bc030f0c783150be02f40b882d50b802f10c5c3680dec3bc0f943cb0f783a80e803b60ed43f510e846613044e913ec50f13784b712204511158445112045e115844510d8429101c4000f883e40f8c3c1100041810cc48a12a04e1147c53a15fc59e16705d317805cb17845da17105cb16e85b8170c5a517045c3167859c15ec53f157c547, 48788, 451, 284⟩,
    ⟨289033, 0x4002c03a01f80b70354109057019106881c106f81b3071c1f307701bb06cc1ae069419d062015e04fc14004f813104b4157058416305c016b060c17f05c819307341f108c827e0a5029b0ae82ef0c4830e0cc43510cf03460d603470d643890e283770e143740d7c36c0d983190ae82c40b202b80b9c2e30aa42900af42b30a602b90b943100de43c70f643c30f3c40310d044a11b0471118c465114c445112c43a112046111c047f121448911f045810ac42f109440b1008409108043410b4436111045811d44a012c84d0142853f15bc58516505bd17745fd1848616181c6161898625187c608174c595156855214e44fe137c4ef, 48592, 453, 281⟩,
    ⟨276681, 0xc0140000004000000400b803901cc08002880e2048816a06e81e2083822209402710a342910a8c29f0a0829a09d828d0a582a20acc28d0a6429809d025608641f507d81e507881ca06ac196062c18606e41e107941e10670182065c1c6081c2110864230094c2aa0bbc3220d9c3880e903b50f48418114847f118843a103c43810c043210883fe10684271140476119847211e846a11b0450115c42f0fd03ca0ec03ac0f283d30edc3d90ee43c00ef83bf0f743e30f8c3e80f9440810f045411e049112c84d513ec51a149051a148852a14e0543151c53f150855f16505ba17605ec1818624195466519f0674, 48517, 458, 272⟩,
    ⟨282610, 0x700000000000000000000000000000000000000000000000000000000000c032013c06601f009002b00cf042014005bc188063019606d01e7083421607cc1ef082422c0938254097827009dc27309c42860a7c29f09f4261098026709a824a08541f407fc21108141e307441e6081422408f823d08e4234091425a09e42990a782a40ac42ce0c0032d0cc431d0ca03520e643d20fac3f6104843a11644601128445116046711c047111f047c1160434108c42c10dc4210fdc3db0fb041110844060f743c60f303de0f743dc0f883ee0fb83eb0fe841710b042c10f044911a04a113444f113e851014ec56b161c59416845a516f05d517945db175c5e717c05f417f8608184c6131850614, 48568, 442, 305⟩,
    ⟨288889, 0x800500190078014001801a00ac04801d408d027c0c403d4126051c16a060019306901cd07b8200086822308bc243095c26509b827309c826d099c27009e02800a1427f09d026b0958254095825a096c254091c23908d023208e423708dc23e091c25f09d82830a482940a942b70b142da0bdc3130c8432f0d143580dd439c0f1c3e91040431111045611bc484123c495127448a11f847811b04591128433108c423107c41610283ff0fd03df0f4c3d00f0c3cb0f583d10f403d60f503d90ff0427114047412644bd13584ff1490538153456815f459716f85d617605d317545d217205cf17705e717c860e18a063c191065a19e0676, 48249, 454, 282⟩,
    ⟨295323, 0x5c0000060034013406a01ac05300f80380110064024c09f02cc0ba03240e40430121051016905f819a06d41d107801f0080421a08a024909782640954253091c254097426f09cc275099025e096c26209bc2800a382910a442870a0827e0a0827f0a3c29b0a9c29d0a5c28b0a682a70b142d50b9c2ef0bd02f40c203200cd834b0da03840e643b40f5c3f20ff841a10d045911d048d121447b11a8468119846d11c04681144435105c408101840710344070fd83e80fa43d90f783e30fdc409109c43c115046211e049813104f2146c533153056015a4576163059e16705ac16b05ba16dc5b416945a816905b017705f2182062418a86581a246be1b806fc, 47867, 450, 291⟩,
    ⟨301191, 0x3002a00ac03200e00410134058018805c0178072022809f02880b003200ec043c12f052817206741ce07801eb07e0210087823d09002450908244091c24108d023508bc22b088822b08dc2410920254098c2760a3c29b0aa82ba0b342e70bc02ed0ba02e80bd42fe0bfc2f10b942e80b9c2e40b9c2e90bc42ef0bcc2f60c2831c0d1835a0dc838c0ed03de100c41b111446312184961264494125c49f128c48f11ec463113043a10c841710183f10f983dc0f3c3d10f743e20fc03f9104442c113847712684c013b051914d855815b4586164459a16885af16b05ac16845971614578159054b14e854b15bc59616e85d418206451a086c81bf872c1d4c779, 47595, 450, 292⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨289638, 0x18404d0190075025010603a810203c80e90434138045c0d402d011004bc11d04d41540568153063c1a105ec19006f41cf06f01ab06a81c606c81f607e420807a0233097025d096024809d826e09bc271091425209d826b09c427b099429c0b802a70b082bf0af83180bb02d00b902f50bb833e0c6c2e80ccc3320ea835b0d103830ec43990eb03aa0dac3990f903c50ea03730ee03ff0fa43e10fc43fe10404581124404104442c1158435107840411484351128460112847812004b0126449112604a712dc4c513144bc12f04fc13704fe148c4ee148c53e153055014c856915f453c1474523148c55e16085b516945c81734604186861a198c635, 46928, 453, 288⟩,
    ⟨287737, 0x80000000004003001a007a02040c503ec13b059c18307301ed087021f07dc21f088824708ec20508c41de076820e07ac20a071c19e06c017e06801b805b4176053410e0500180075c212081c20f087027c0b7031f0d5434e0c442f00bb83190d983890ddc3400d103720fb44420f9c3990d443010c342fd0c3c3030a4c26309342a70c983520e2c3560bdc3400e0c3d010b440b10c844410a045512884bf139c4ad125c491132c52314044f613ac4971298497128c49911a843e0fd03fd100041710e845311a4463114c488123049f13004b713644fd142054e152858f17945ed1898629187865218c864418d0606186860517785f5, 46828, 457, 281⟩,
    ⟨290847, 0x4000000000000000000000000000001100a0044017c07b02840cf042414205c419206e41dd07a4209082420c084420c0890215081c21007e81e707a81d307581da07041c10670183062c16d05a0185061c1b6076c1f208b824409c02a40a942c50b942f10c8c3330ce43490d4436e0e2038c0e703af0ec03af0e7838b0dd43540d1c3260c102eb0b442d10b282ca0ba42f10c443330cf436c0e243a40f403db1014432110846311c447712b04bd137c50113e450314144e613844c612944ad121c47611a843d111043c10a443010bc43e1168462121849c127c4b212f04c7137c50714ac54a15cc59716ec5e217f862018a4630191064318e863518ac6211890624, 46735, 450, 296⟩,
    ⟨294902, 0x1c0000018026013808303140d1032c0bd02b40ac033c0ee046414b058c185062c180060c17e060419106381a206e01ca07a42040808211086020f0858214086421e08201f707a81d307881e707b4206087422e097c2730a042a80b202e30bfc3040c5c3230c7c32c0c7c30a0c543290cc83580d7035f0dc43670d4c3400c9832c0ccc3310d4c36b0de43940e9039c0eb43ab0ea83c10f203e01008405103440c0ff8415109c432115046f12244b913104cb13604c612fc4b7125c48a11ec46c11d0467118446e11e448d12bc4b7135c4ea138c4fa13f84fa144052214f056215e859d16a459d16885aa165c5c417785f61878639191c657193464d18fc638, 46306, 453, 291⟩,
    ⟨297172, 0xb806802640bd03540e803ac0d303100ad02a0098026408401a408302540bc041413906541dd08a02570968255090023a090022908841f6073c1d007281c206b419d063819507041d807dc21f08f426d09f42990ab42b60b402d50b4c2d20ae82b50ab82790a142810b0c2e50c2834b0d903cb0fe042310203e40fa83c60ebc3560c582e30b302c20ad42b80b4431a0d103900ecc3f710dc45712104651234498128849411a8451111c4601178451111043c116048411d847511e849612f84cb13604d1137450a13e44e512d4493122c47511b046111dc4a613685071470550168c5e8187c6231890633191865918a85f2177c5ca17b45f317805db177860e, 45976, 453, 292⟩,
    ⟨295492, 0x3901e808502640a903800f603a40d203240de03d8101041811f050414a056417005dc17f05b017806381a707281ca070c1ee07e01fa081c1ff08841f607c01e706fc1f208182170868226097027b0a682c10aa02c80ae82d50ac02890a602b10b402c30aa42bb0b882fe0c583050c983420ddc37a0d9034a0df83a30dfc3580cf43540dd837a0ddc3650da03b90f2c3bd0f103e410a843c10ac425107042c111442610303f7104842910a443c10c048112b04af12a049512d04d713044d212504a112d04a012c84b2135c4da13884eb14144fd1430509144451314cc533156458116ac5b016b85a417145cd17585d117585e2181061c19186511954630, 45718, 455, 289⟩,
    ⟨288406, 0x2a01f80af02c80a502d40f604e015d0588156059c1940678178056012704181110438111040c0f904dc16106681d1072c1f2084821808341d1063c195068c1c107841e8088c26b0a3c2be0b402d00ae42ac0b202c70b002ac0a682c70b542b40a5825508d023908f02600a702c70ce03960f0c3ea0f2c3910dac3560d0430e0c103130d4c3bb0f743e51034414109c41b0fc83dd0ee83aa0fa03fb0fd83e40f043c80f343bb0e943960f4841c11a44b613304ec147051d1480504131c4b21210477127848d12184aa133051414c050b143850e145052b144c50713d44d013dc512144c53814ec53d159859617585e417045e6185862c196c661, 45480, 457, 286⟩,
    ⟨288496, 0x7006802d012406802480bb03b011d050c163060019d06a81a8066c18805bc15704f011e04100fe042811b04ac141058819406f81bf07101dd07901e107ac1de07241e6080c21a08bc25309e82aa0b682f30be830f0c582f90b942cd0a6c278099024308b022f092825809d02a00b303020cec34f0d6837f0e4838f0e483820dc43700e383960e343a00f083e110104181034418108c4140fe83dc0edc3950e203860dac36b0e403b10f5040f110847312c04d513a4500144450e13dc4ed133c4b512ec4b812844a313084d513b04f513e850014104fd13c84e513a44e513ac4ee13d85001464538156057316645bb17745fa184461e18ac6341904640, 45262, 456, 289⟩ ]
  | 150, 147 => [ ⟨307676, 0x400000000000000000000e00e803601e007802980b103080d80360105039c12403a414f045c170053418f05f01b306c41e007781e107fc1e408581e70890205087020408d421b095824909c82b40af830b0c0833e0d0c35b0d243660ce43360c7c2ff0c742ec0c6c2f40cb43250d9c3630e943ab0f043d40f1c3ee0edc3ca0e1c3ab0dc83930dbc3980e4c3a10f2c3b60f8c3b10f543970f2c3770e603630e8039b0ed43e60fcc43c109848311b04aa11ac4b111d84cb12584b712f04ba13384c213744d814344ee151c523162c57216e85c71780601181861f186064518cc65a18d8670198c6851a946971a986971a8c6821a4866e1a8c6641a7465a, 49120, 448, 289⟩,
    ⟨302062, 0x3809504640ab04c815e0624135029c11e0260018019c047016806402e4138039016d07501d806c817107c018f051c16205f41c5056c1c508b41fb08381f208d422108382340910253091c2ad0c0c2fc0bd82d20d0c2da09e02d80a782b209902fb0ea03030e303cf0f6c37e0bb038f0bf02830bc42f30d242bf0e7046f101845d119047c1040365104436f0be03160c783570bfc35b0f143a50f303d910343e20eac42510004110fe041e11344411164490114046911c44ad12a84b712004d714984ed1548581169c58b150c59b154850715a054f158855d15f85b11708602197060e175057d185457d14d852615dc60116bc6491b986971b506dd, 48754, 449, 288⟩,
    ⟨283910, 0xb0068012405d024409202ec0ae03b010b041c1580548160053c15406a01ae06ec19605d01ac07441a3063c19c067c1b9065419205d0191068017106b417806a41b206841f607dc24a092022c09542a20b482e00b8c2e60c002d20b882e50c0c31e0b3c2d10b683040b982d10bc83010c6031a0b602dc0b9831c0c582e70cd031c0bfc3080cf038a0e9c3880dec3c50edc3dc0fc841510e0416112442c116c490127846e11a44af129847410844641224449113043410543e50fb040810d0447109c432112044c120c49312e84fd1448513145453715f458716305a116945c817585b61640578172c5c8161458f15ec58715b055d15f8563, 48515, 452, 283⟩,
    ⟨289005, 0x4402100fc080031010004b016106741d107c01fc081c212082c1ed07301b2069019a05e414d04540f903c4107047813604ec15e06101ad07181d7075c1c906dc1b507181f308a42550a182b50b6c2f60c4c3350d4c3620dbc3750e243970e943980e203730dc03740e2838c0dd83330bb82a909e02560954254094025d09f82b50bb83250d8438c0eb03d11008442119c4741180441108c418106c43f11a448711ec46b11c04811214472113c42d108442810dc43d11084471148454113844a114c46611f0485122049e13244f8147454415e05a517305eb181461b18d063d18dc62918a4610179c5b9160054e149850b13a44ca, 48407, 454, 280⟩,
    ⟨278370, 0x4c02a011003300b004701bc09403140f3044412b0510155051013a059419e06941bb073c1f808b425b09cc26809482800a0c278096823a08cc24308f0243087021b094c27009e426709ac27009a424d08281bc063018606b41ae0704220099c27709ac2770a8429f0aac2d50c743670e183980f403ec0f103710db43b30fcc40d104c42c110c447110443510243f30fc44000f843d70f483dd0fb041a10ac41510bc47c120046510d43fe0f703cb0efc3c40f1c3e2101441e109c414111446d121048a121847212084a1136c4eb13ec51d14c0541158c58416705ab17245df17705cf174c5cd17605e817d45fc18005f5, 48199, 457, 275⟩,
    ⟨279785, 0xc00200000000000000000000000000000000000000000000340280110060020009902dc0da03f8122051416006041a006d81c207201d007781f20844228090c25809a027309e427309c026909c427509d4268095823f089c21b0860220087421b08201f807a81e007881f107d8208087022e08dc24509442700a442bf0b742f40c0c3060c403210ce435a0e043a50f243e30fe04061078432112846211d046f118044b10c842310a442d10cc42c1080417104840d1034408103841210304080fc03de0f443ca0f543dd0fac3f81004410105041f10c0445116c474124c4b613384ea1418522150055b15e859716985ae16dc5bf17285d517705e117945f117fc60117e05f3, 48295, 445, 300⟩,
    ⟨289380, 0x5001e008402d011807d023c0a102a00bc03500fb04bc14a055416105e419206541b6073c1e60824227095825f098827c09a827809e827a09d826409b4263092823908c823f092c250095825b0980258097825d096c25c092823a08f025309d827009c427e0a582a70ae82cf0bb83080ca43330d103610de038e0e883bf0f3c3db0fb440a1090434114845c117846a11c4483119c4591164454115444410d043710ac43610703fd0f903de0fb43e50f903e50fac3ef0fbc4171090431113846612284a012cc4c313144e214005011444529155c572160859316a85c517705ec17f06111870617186862b18e0639190063218b0611, 48035, 456, 279⟩,
    ⟨295503, 0x20018008c03c0134057017005d00f003e010c0740204091027009902c80ec042c131052816e066c19406ec1d5076c1f907e021b08a022c094825409402590944265097427109f424d09542530978265096427a09cc2690a302800a1028c0a1c2920a082860a6828f0aa02a70a942ab0ad02de0ba82f60bfc3050c6c3180cac34c0d3c3660e0838e0edc3db103042910c0449114445e11c848411fc46c11a4461116c45a114844910ec43310b8424108041b10344010f803de0f9c3fa10043fe106441710c046a12044a812f04d213dc4fa14a4544151056315a857a163059216d05b616a85b216ac5c117205d217945de17a060c18c06611a046951ab06a8, 47647, 450, 292⟩,
    ⟨299456, 0xf005805701c407002940ab02d40a901fc08a026409c02d009703b011b04ec16805f01ab08e42640a3c28709bc2690974262093020e07e81ef07581db0784218092826109b42830a5c2b90aa827909e02900a4c27a0994262099c2860ab02d40bf831c0cf833f0c9c30f0b3c2dd0ba02c90b142bc0acc2e00be43310d283800f783d10f5441710c444b116044a119445812404c312d049611c445111c846a1114453111c43f10a4408105842310543f20f4c3e7105841710543ec0ffc41d114048612fc4d61460553160459016dc5d217185cf169c58715f85761564537146c55c153457616045a617d863a198069e1ae86e71ba46f11b946d7, 47307, 454, 285⟩,
    ⟨296963, 0x7009804f01a00770214090028c0b903400d603780f5042c10603d00fc043012204c412704ac137055017105c016b05b417f06841b106fc1d907a0200087422e08f824d099c27f0a0827809c427f0a5c2940a242960aa029f0a442970a4c28b0a5429c0a2c2780a1029c0a902a50ae42e50c183140c5c3220d003560da437e0dc436a0e1039d0ea03a80ef43e70fd83f40fcc3f2100040610144000fb83e60fb83f90fec3fd106c4381108445111c4511180463116c451115c45b11484541174464120c4b312f44ad12cc4d713cc4f313b04fc144051c147c514149454e15bc58b162858a168c5b417245d917a05f917fc5fb17e85fb17f85f617c05fa185862a, 46959, 450, 294⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨285479, 0x80000000006005402500f404f019c08702c00de0418130054016f061c1ac07341ef07f81ff07f42040858225088c21808081eb075c1c506d419e064817e05b816d05c4186062018d065819f06bc1ca079c20b08d825509f82990b502fb0cbc3440d2c35c0d583630d5c3720dec38a0e1436d0dd03700da83490cec31d0be82d70b482eb0b702ec0b942f60bf03060ca434c0e1c39d0f183e91064435114046511d848011f848612404b213044d013544d7137c4d1134c4c312c4496119844410d043410d443c110c44a112c44f116446e11f4487122449612c44d913fc520150456416405b8177c5f218006071840615185860917e45f017c85f6, 46561, 454, 288⟩,
    ⟨291548, 0x400e0064026012007a02a40cd03700fc049415105e419806981cc07701e407bc1fe0840214083020707f81f407ec1e707741cc07181ac06901a706b819906901a506e41c007681f8085822008e424f09c428d0a942c40b502f10c183250d003640de43910e1c38b0e143840e083870db43650d383460cd432c0c9c3210c443150c303000c083110cb03330d343630e183aa0f5c3ee107043a1188472124c4ac13144c013444d313384c413304d113284b7128c49b124048911e0471114c44b1114444111445b119448212244a412dc4ce139c510147853b14f455215b859316c05c81774604188462f18d463418c863b18ec6461910645, 46445, 457, 283⟩,
    ⟨295135, 0x20025014808702c80ca030009b028c0b4036411304cc138048c11d0508153061c1b106e01a8061819106b41e4086822e08d8212080c20c083021c086420c07b01b206f81d507c821b087021f07fc20b088024c09ec29a0ab82b10ae42e00c383340d6c34e0d4432c0cd83520d6c36c0d8434c0c9831a0c843410d183560d103400d0034c0df03930ec03930e303780de43aa0f483ea0fd43f10fe4406108045f11984751194453114846212844cd138c4c912c04aa12704a512ec4b512884721158450114048b12b04ae129048a12504b113945261530557154454e158857a16a45ce173c5c116945a616cc5dd187862d18bc63c18fc645190c654, 46053, 455, 288⟩,
    ⟨296496, 0x3009005b01d809702ac0bb03180db03f011004c414d059816d05b0153058c154051814c0548159059c185064419806b81da07a82110838221086822d08e024d08fc23808b421b08041fa084822d09542750a502990a482a20a4c28c0ab02e00c743350d6c34b0d083190c102df0bc43010c783470d783400ce431a0c4c31f0d803970f383f70fe43ec0f443c00eac3a10e803cd0fe8414105c4060f943d60f1c3ec1010432115447a1238488121c49e124849e12b84bb12e84cb12f44a111dc46d11c448312744a713384d613ec51114d0534152855615305341510553159456815cc57815f0583166059d16d45d61804622190c66119e867b19dc665, 45745, 455, 289⟩,
    ⟨297455, 0x4004004901b40ab02f409a035c0ef039c0e203300e203700f703fc0d403fc10c0498138051c18e06281ad07bc1d407a01e407c420307fc22707ec1ec08301e307e01e907301e9076c217087022f09902530a6029b0ad42ad0a402bc0aec2ac0b202920a882b10b202f00b903090c743370db036a0dac35a0dc03910ddc38f0d9c3570ddc36e0db43500ce435a0d503880e4438d0ee03db10584251100449113046411c845b115c42f10ec421110445d10ac4571164492124c48d12d849912b84d612dc4cb12f44d0133c4c1138c4b313184d8130c4ff13d8500148c52015a456015e85ad16645d017385d817845b017605ca174460d177060418f864d196462f, 45457, 453, 294⟩,
    ⟨289233, 0x140084032014c06a020c0a102f40d603c010e048812e050c14c051414e054414004f013a04dc13204dc149053816806581a506dc1c107041b806b01b606ec1ca07601e8080c21208902370928254095826f0a0c2980abc2c40b342cc0b282b60a1c2810a2427809dc28e0af42d00b802f50c183140c703250cc83420d2c3580df838a0e2438a0e543970e183870e443a20ecc3c90fa43fd101040710384080f783d30f5c3d30f503e20fe84041058439111444e116c472122049b131c4da13784eb13a04e113384c112dc4a712a84ad13184de13b04fe142450c1438513146c5161460520148852f15185551580571161059e16e45d817c05ff186062618c463f, 45208, 454, 293⟩,
    ⟨288857, 0x14015009803e015c06b02200ac03440fc047c1400568170061018e064418a05f016b056814b051413f050814105141500588176062419406881aa06c81bf073c1e007b8200084022208f025d09fc29d0ae42cd0b6c2df0b7c2da0b402c20ac829e0a2c27409ac26609942740a402a70af42dc0be431b0ce034a0d8437a0e143890e4839d0e883aa0ed03c00f403d90f803e70fc03f30fc83e40f743d10efc3b00ea43a30ea03ad0eec3cd0fa040b10c045d12044a913144dd13a44ed13b84f113b84eb13844d1130c4b912e44be13284d113644db13744de13844df13944eb13c44f7140851714b85491594580165c5b017385ea17dc608184c61d18b0637, 45055, 455, 292⟩,
    ⟨292302, 0xc01f007c02f00e403a01c008102dc0be03400f703fc14804f816805b817c065c184064419a06441a005d0173058c16b060016e05a416d05bc18a061c19a06e41c307cc1e5080421508fc26e09d42810a6029e0b342bd0b4c2d40b502df0af02b20ab02aa0af029f0a3c28f0a242b30a902c30b3c2e60c1c30f0c843480d8439b0e3039f0ea43bc0f883db0fa83e90f943f70f783d60f783d50fb03bd0ee43aa0ec43c80f103c60f503d8102440310a044611a449812504a712dc4d013e04f413c44f2138450013804e4136c4d913884c612dc4bc12d04de13204d413184cf13e84fd148852f153056c15d458716845ae17805ed17e85ff182861e18c862d18f4618, 44794, 454, 295⟩ ]
  | 150, 148 => [ ⟨303657, 0x18c0b703b011a04140f8046410003580cb021006500fc07302940c60394134049411c05941af069c1af07241cb067c19a06bc1c407a01f807cc1fd07581dd07e821e08b426909e825109a029a0b442f20bd82fd0c3c2fc0b7c2d60bdc3310cc83190c7c34f0c883090d103550d683220ca43360ce43330da43a80f183f1107c3fd0fe03fb0fd83d60e983870de03300c8032b0d9c36b0e583a90f643f90f3c3d3102842710e042610c0442117844a11c44bc124c45d1178474123049d13184fa140051d14d0553156459116e8577151055815c857b15d45b4172c5fc17c85e118b85f8175c5c716045ae166c589167c60d1a1868c1a0c6ca1ad06cf, 48516, 450, 287⟩,
    ⟨283816, 0x70049015806a023007e028c0bf03740f8047c13404b414905c818a05b017706981c40640196072c1bf059018b06b81b506cc18e0608192063818006601b506bc19006f41dd07dc20e08cc25209f827509cc2bc0b482db0b702f40c202f40b002d70bdc31a0b742c70c142eb0b402e30c0830d0c2c2de0bd82fd0bec2e70c3433f0cfc31c0cd43530dd03890e0c3bb0f743c90f5c40a109043610d044d11cc47911ac45d12904a011784661238485116042b10b043d10cc40b101041f10b442a1088445114045311a449313204c3132850d14b4536152857b161457c16505a6170c5d516a458d16945a215d85a1168c58b15d057015b056c, 48288, 452, 284⟩,
    ⟨289529, 0x13010804d024c0ce0420137057c148058416306941d207c81e006e819406a41a307181b2067016604c413f0570152058414e04d8133052418106601c207c41fd088c239089c24609e429809fc2700a742a80b2c3140d383740dec3510da439e0df837b0e9437d0cd432c0cf031b0c143180bec2bc0a5029d0a342cc0b4c2e40c103360bec3290dfc3ad0e7c3dd0f303e610244261120488119c46311684631164453117045110c4445115045811384451210479120046f118844d1138441117044010fc43f119449313304e313fc518159c58416b85c017505ca175c5f1187060017cc5f018205df179c5ab15fc53814c452a159c555, 48176, 454, 281⟩,
    ⟨280389, 0x5c025010404b017c06c0188081020c0af03ac0fc04cc139051015905301730564180068019707041c007c8229088022f08d821207fc23309ac273091022708ec24f0a2c260091c240092428e09e427d09f82920a6021d06e01b808b8272096c23607b020c0ae82eb0aec2900a343150d403200d303450de83b50e4035e0d883c30fb83f50ea83921034468119840a0f603d7101842810583fa0f6c416113040a1004410116044e10f8421102442f10904230fec3b90f40402103442e10e041610b043d113847d123449f127c4a813284da14605491524566158857216605a1173c5e217605d416c05c816e45c517a05cd17885d8, 47895, 455, 280⟩,
    ⟨280326, 0x600000000000000001c01a00bc0380154070022009902cc0d403c411c052817706481a906e01cb07681ed082c211086823009702770a0c28d0a0c27f09d027a09b426c097c24708f822b089021208502140820207080820d08301f707c41e507941ea07ec210088424e09e02880a782b50b602fc0c683270cfc35c0dd03800e543b00f283fc1068435110844e113844c112c444112043c10f443610cc43110c044410a842a109842710a841a10483f50fd03e20f543d00f4c3e20fd44000fec404104041c10b843c110445411c848a12984ce13b04fe1468534152055e15d458b16685a016a45b816fc5d217b86001804606182c607184c618, 48004, 453, 285⟩,
    ⟨287527, 0x3803900e805501a807a025c0ae03480db041c11704a416305ec1ac06ac1b607901f60898236096827609982670930254097825f097425f09d428109d4260098426b095425308b424b08e822408f422308f822208a024708e825a096425d0a1026e0a442980a982bf0ae82d60bc43150cc83540d903980ea03b70f683df102c3fe102444010d445f117c45d122045a11c845d11844801148452110442d10c840f10283fe0fa83eb0fbc3f710303f80fa83f80f3c3ee0fa83fd10a441d111c45a11ec4b0126c4dd13e851214e450a14f055c15c858f16205ab17345ca17685e8181461317e061d189863d191461518dc633, 47819, 458, 276⟩,
    ⟨294898, 0x68034011c06801d405e0160059018c05f013806b01b0077020c09c03280de0414129056018706b01d907e020f085c21d089022a08ac239092423d090c23b091824b08f425809a027509d42760a0027809c02720990262099c25f09c027409ac27709e02850a3829a0af82c60b3c2db0b882ed0b9c2ee0bfc2f80c043010c6c3380d383710e443ae0f2c3ec1040433113c4701208481121446511c846b115845c1144456111843d111443610a441d106c41a105c40c10383fd0fbc3ef0f883f90ff841610e845411bc48712d44e213ec51914d855d15b857a162059e167059b1668594164458d16685a416ac5be17045d617ac603191c6781a486a11ab46cc, 47426, 451, 291⟩,
    ⟨300716, 0x700260000011009c04d021c08901f006701e40a702b80b403a40e1046011b04c016a06a01e407c820408ac22f08dc260095024108fc23208bc22b091425f09b42520880217095424609c02870a082690954278099826d0adc2c40af42b20a802b60ab02bd0b5030a0c242bd0b443080b9c2ee0bfc31d0c6c2f10c903560dc039e0ef83d50f643bb0f604081088469126048f11f845b10fc46e116448512e44a211a446a115845f1118445117c43e109c3e20f884060f8040810c040b10a444211e049f12bc4ef138c4eb1454514154459115f85881608573164c582163c59d16a85b916bc5c5177c5fc1924656194866e1a5c69f1ad86b31aa46ab, 47026, 453, 288⟩,
    ⟨301565, 0x3002e013006e01880520154077023c0bb03d412804b414104cc12a048411e048812804b812c048012304e8173072020508ac22608d0242094c24c08f020d07f41f2085c229093c2770abc2de0bec2f40bd42f30bc82d10a60257089022508d425409a02920b282fb0bec3040c283380cfc32e0bc82d50bc03250cec34b0d6c3940f403f40fb83e0100c42a10d44110fb43e9100c41d10b842110c843c10d041a100c40f10b044010ec42710d8465122c497122047d11c046c117044110c043a114c46811f449c131c5051550576161456a152452714a453014dc52a14b852c154457417005f818ec6721a906ad1ad869519d864a18d861d18405ff17c45e4, 46711, 452, 291⟩,
    ⟨299909, 0x3201c406f02840cb02f40ec03e80e4046411503d410f04080f503b00e603680e7046012c048012904ec13f055817105f016e060018c06401b1077c206088c24509942b00b302cd0b6c2d40b682d70b082c20b0829f0a802950a202b60a9c28e0a6428a0a20273099427d09882640a2028a0ad42d20b883150cf03770e2439a0ee03b30f303da0f684030ffc3e30fec3fe10784251040433108841e10dc41f107042f105c412104c41f10a04081038419109042d10f4440111c451112046a121047d11cc488124c49512e44c8131c4f5148053815b459616985a016785c017405d1172458e160c59715d8582164057e16b05b916845d417bc5fd187062e194067b, 46391, 451, 294⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨291852, 0x1c0000000000000000000000000000000002c01700a00430154076028c0ba0364109047812e056417c06581b3072c1d807a01f207f4203081020707f41eb07881e0075c1d9073c1be06d81aa06c01bd06f81b906e81c2075c1f7083021d08cc24b09842770a4c2b90b442e50c043180cb03440d7836a0de03820df83740dcc37d0de43680d783520d043390cdc3300c8c31b0c4c30f0c583220cd033e0d4436e0e203a00efc3e4102842810fc45911d048d12a04be13104d113604cd131c4cb13284b912a049c125848d120c47f11a44621190457115c46611ac47512204a012b84be1370505147852714f8550158c58a169c5b5173c5ea180461a189063218c862f18dc64018fc644, 46166, 447, 304⟩,
    ⟨294328, 0x40094049011006901dc0a602dc0d503640e303940ef03c810f0444128048812704f814c05e417c063019606b81c507541e407f81f7086020508201fd07f020b08101ff07e01f2082c20808102130824216085422008cc24c09ec29c0ac82d70ba030a0ca83280cb43260cbc3270ca83360cd03460d383440d0833c0cfc3450d003420ca834b0d4436a0de83900e783ae0ed43c00ee83dd0f643e70fc83e40ffc40910a442f10dc449115c463120c47a128c4a112c04a8128c49f12904a512a0491124c498126c4a7126449d12704a012804a112bc4cb138c5121498546159457c166059b16945a516a059f163459116845c117745e6182061f18c865a194c663, 45803, 453, 293⟩,
    ⟨297713, 0x6c03e018807d02580b103200f9045412b04cc13104c4135054c15005481440514159058c17f05f4191069c1b207081c9079c1ff088c239090023c08c822f08d423908802110854216087022108cc23f094026509782790a882c70bb02f80c4831c0cdc33f0cb03330cf03430c9c31b0c683310d043320c903220d0c34d0d6436d0e143b40f0c3bd0ec43c90fa03e80f643cb0f4c3ee0fdc3ed0fb040c105840f103c41c112846c121848512404b512ec4c012c04b612e04b0127847f12304a012a448e120048512704bb13184e313f852214ec54c158c56015e0589161458d163058415dc57b164059b16b05b8174c5fe18a465c19e068d1a546a1, 45531, 456, 288⟩,
    ⟨296330, 0x21017409103280fa0438119044410803d40d803200b802b00a602900a502900bf03a411f05981a3078820a087c239090023c089420d084820407841e607a81ca06c01ae07081cd07341ee08a4247098c2810aa82af0ac82c00b942de0a7428f0a6027f0a0c2850ab82d50b2c3140d703760e183930e803a70e4438d0eb03ab0de436c0d8c3430c6c2f90c3031d0c2832d0dd038b0ec03e5109047511f448712c04a3124048211e4466109840710a443e10c04321160458116846512044a112a84be13b44fb14084fa13b44e613184ab12b04ae12844b313344f41440539159858f16d05e717e45fe17d05e816ec59f164859116585b1174c60318506251888620, 45204, 454, 293⟩,
    ⟨290152, 0x1800f405f02400af02e00cd03b8103043c12004b012204c815a053c148054414005141490550162059017005c819d07201bc07041b5064c19106801d307d81f007f01fc07e821608e026709fc28c0a6827f0a182a30a7c2dc0bf42d20b1c29a09c425809b42b60b542ea0b842b80b202e80c2c3410d9036b0d683520d303480e103ac0ea83bc0ec03930de43680e583d0100042310343f30f2c3b10f8c3f00ff84160fdc3d30f383e31060449118045c117846f119048412cc4d013bc4f313ec4ef13204be12f04c713144c613444bd12ec4d7139c50714685051438518145052d1530559151054e15ec578161c59a16585bc1778601187862f1944632, 44976, 456, 290⟩,
    ⟨291497, 0x5802d011405901dc08e028c0b703801010464136053c16805b417b05f8187063418705f817b05bc169059817005d417305c816f05d418106581a606d41c2075c1f1083422208ec25209a02790a502af0afc2c60b2c2ce0b402cb0b102b50aac2a20a742a10a742970a5c29e0aa42b90b482eb0bf43120cc03510da037a0e203990ea43b90f203da0f843e00f883e80f9c3df0f703d20f283c90f2c3c90f043bb0ef83c20f483de0fd440b1080438116c47f125c4a712ec4cb13684ec13d04f813cc4f113ac4e513744d113284c7130c4c413344cf131c4cc135c4e913e8504143451c14d055515c059016705ac16d05d217a46001834617187862f18e863e, 44791, 456, 291⟩,
    ⟨296248, 0x600000000048024011006101fc07501e40b5035c0fd049412704981300508139058419506401a006741a0069019c06f81b0066419f061c18a0618188062c186068c1b7072c200082c222091826c0a042790a882bf0ad82ca0ae02b30ab02b50b4c2c00b242c60ad82ca0afc2c30b1c2d90bb82ce0b682e20b7c2fd0c8834e0d543610e3c3930ed43d70f9c3ff10084000fd03e00fa03ca0f383de0f283bf0ec43c20f183c50fe83fb1008418109043d10d4450119c476128849c12904ba13284e7139c50414104f4143050813a84da13404d813004be13284b5130c4d213544f51438538154c572162457a161859e16e05cc17a060817f861518c462d18d863d196c655, 44478, 453, 298⟩,
    ⟨297113, 0x500d003c018c03e01f80780178065009c08102740a4026c055033c0e003a410c038c15e054816206b016b06e41ab06d01bf05ac1a80688193069015e06841ab066c1ce06841dc07901f108681d7084022f092424e08482730a5429a0a7029c0bac2e00b602e90b442f40b0c2cc0ba42910aa02a50b882db0a202ef0c243300ca03030e2437a0dd83840dc43cb0e5c39b0f8c39d0f583c20fbc41b0ea43f40ff44080fd43950fd83fa0f403d60ea040d10303f6110843211c447b12504d612404ce137c4df1394499134c4dc13584c712884dd136c4d713a84c213c84f013f0500131050b1450522148850615dc569160459f16145df17145ec18145db17f860c192862717745ee172c5ed, 44160, 450, 305⟩ ]
  | 150, 149 => [ ⟨303071, 0xa4087034c0ff046011b047c11603a80b8024c07e01f0080025c0ad02f80d9040413405e018d06641ae06e01cd07701e4079c1df07ac1eb07701d4077c1ee07b41f707d0204089c25309fc2a40ac82be0b3c2ec0c683250c9031d0c5c3250c7c3270c843100c5c3170c483030c4c3240cc033a0cec3530d803870ed83e00fa43f70ff83fe10183ee0f003800d2c3490cf03430d1034b0db438e0f283ef103841a10b442b10a0441117046411e04861214476119c46611d446a11ac46511b0496133050b14b0542156c57115e457b15f457815c057b162059716b85c9177c5fc1894622174459a162c582161059516dc5e918786651a646a91ad06bd, 48281, 450, 288⟩,
    ⟨282264, 0xa803a010805401cc09402d40c603bc11104a413e053c16b05e419906341b4069819b05b41a0067019c05d417e064019b06401ab06941b4069019706641a907001be07401e9085420508ac2440a182720a002a40b482d00af82ca0bac2e80b342cf0b842f50b642dc0be030f0b882e70bd03310bb02d40b543000bd42e30c2032b0cd83200d543780e643790e983d110083f4101041310e841e10d0444119c468111c468119c48711a048611f0487110843910ac42a106c415108842c10bc42b10dc44211b046711ec47212c04b113844fd14945231514557161059116645b416e85b916b45a116e45a11678577160456b15b0553159c558, 48048, 453, 283⟩,
    ⟨289279, 0x14012806d02500c70430122049415d05a816105b417106701b30658196069819d06841a90734198063c16e066c171058c1670534133056415a05a41a306cc1f0080424a094c252098827709c42740ad82a60ad02d30c643340d1c3920dc836f0dd43740de03320cb03470c6431a0bf42e20b2c2e70bac2fc0b1c2d20bdc2f20cc43490ca43420d1437b0d783910f383b30fa041c114844511c848812284601228473110c434112c43710f84471138460117847911cc47e116c461112045710fc433110045a11b4487130c4df144c5201574586164c59a16805bd16b85c717185e2175c5e317bc5e717585b2169856315c456c155855c, 47945, 454, 282⟩,
    ⟨282897, 0xa403b00a004801d00b0031c0b302c40b203480ee0538188060014604c0176058817906a01850584150067c1e307c01e107641fd07081ab086c1f407b820d0a84282086823e095c251093c2920b2425509442930b3c2cb0a202ce09f025e09602850bec2850aa42ee0a2c2940a7833f0c643240ccc2d70c7c3270dc03ac0cec3300c1c38a0e543a310883c50f603980ff041d0f80412103842a107440e119842010f841c10e44300f0c411115845b107443c116c3f0101043510543f91064455113443e10ec46411c446812704d512c84b813c85431504536159058215fc59917245e016cc5b516f85cb17a45c8166458315ac5a817405e8, 47635, 454, 283⟩,
    ⟨280750, 0xc011009c03f00b004701f4089027c0bf03a8104049815805d818e06c41c707901d907d0236087c23b09682770a3c2840a382a80a7428309a0260096c24308f821f084020e08382180864209082c22608101ec07801f5076c1d107741ea084421308f02700a4c2b00b483050c5c31f0d4c3620dcc37e0e443ca0f643db104441910f844a1118452114845a111443c111c43c10ec4421104451110845510fc42d10d042710a83f30f783d90f7c3d70f503dd0fa43fb101840f10744281094436114446211b0484129c4bc13344f7146452514dc55115a857616085a0169c5af16f85d317a85f4181461418506151844638, 47678, 458, 276⟩,
    ⟨285784, 0x5000000000000000000000000000000000000000000000000000000000000000000800c00500310110068020009902cc0c103840ff047c139051016505b819f06c01e507d8212089c23b094425c09a026d09942620970265099426e09b026b097c25a0940261095825408e822d08902140864212088021608a42240900249095825e09ac26e09e82810aa42b30b702ea0c283190d083630e443a50f183ce0f7c3f7100c418106443610dc455114846d11b847711c847111a845e111c44010dc42d10544100fec4000fe03ff0ff03fa0fb43ee0f943e90fa03ec10004061068424110445a11e849b12d44cc13744f5143c52e1504549158c565164c5a417405db17c45ec17fc5f81844615186861a186061a188c61d, 47605, 438, 317⟩,
    ⟨294323, 0x180124064019805b017006201900780220070014405901dc08002480c1039c108051418a070c1e707d820f08a823208c823a08c8220086422a08d823e08f4241091825a098c2720a0827b098c26209dc270097425c0988250094c2730a1026d099827409fc2850aa02c60b3c2d40b9c2fa0c203060c082fa0bd82f60c303270cc433b0d5c3850ec83e9106843a115846e1204492124c47911604551150449110844f111c43110fc45d115043d10f0431105040610384090fbc3e00f843eb0fd840c109c443113c46b12944d413ac5001474531154057716485a2166458b164059a164457e15ec58016505b017445d917705f118c466e1a2c6a11a6c68c, 47195, 452, 290⟩,
    ⟨297448, 0x5c02700c003d015407901a404501e80bc03440e103bc10d03b80e6044014b052016106981d807481f408782390894228091028909cc26d0844210076c217086825f095825609302770a0c27a095c28e09ec282095c28009c8248092427c0b042680a8829d0bf02ac0bb42f80bfc2b10b602fb0bf42af0ca835f0eb43630f3c3e60f443c80f8841d0ed03e31048462106c4251154478111046911ac47c1070475124c4da11c0463110844b10cc432112c43d10fc42d10e04120fd03e7107845d11a845b12044b0136c4ce143452f153c516152055d159453015bc56f15d056516f05cd175c5cd1880624190464c19ac642195c64b19ac64219f468d, 46753, 454, 287⟩,
    ⟨299210, 0x30068033010005c01a407102380af03340e103bc104045011d04a4115044012704c013004a012e04ec1520594185064c19d06f41de07d820808702260890214089c238091c253097c26c0a342b00b082c60b082be0b102ba0aa828b09b426d09b4266099027d0a3c2b20b282df0ba42f20c1831e0c883240cb43340d283620dbc3890e783ab0f003d70fc83fe10043fc0ff43f21018418103c3fb0fd8400102c40e102040a1040428111444e114c45e11a447511e846f119c46e1198464116045a11a847b12584b513444e113f0507144c523147c524149451d148c53e158056c15c858916a45c817c06151898630190464318e46331878617185c60b18045f2, 46476, 451, 294⟩,
    ⟨300790, 0x4804e01e00a602880bb031c0a502b40d304100f303900f403f80e1043011e046c0de050c129050413a055c15c0564176065419706a41d506d81ef0804227086025909e029c09f02a70ab42be0abc2da0b282a70a902a70ab02b00aa42980a382830ad42930a2827a0a482900a8c2b20aec2a80b582e40c4c3390d3c3510dd83a50ed43ac0f583d80f7c3ed0ff44020fd43f5100841110a84261034424108c443107c41c106c429105443d108c421102444510ac443119045f1114453120448e11a846f12a847612984af138c4c813ac506150453e15bc5751608576169859016605ae16b05a416605ab16605ce172862817845d717685de17e060e18e4646191c63d, 46125, 451, 295⟩,
    ⟨285451, 0x1000000000200000050047017006702080b203800fd04b815e055415105c81aa07201bf06f01d00788214087421c085c20307ac1d406f41b105c015a06601a5066017706241ab0650191073c1df07281ab07c423208bc24f0aa02f10c202e70be433a0cb03210d183810de03390ce03530d6034c0d783820da031b0bdc32e0c902ee0c143320cb02f10ba03320d3432d0cdc3870ee837e0da03c00fc840010a4455124848d120c4a012a449e12384ac13584be128c4a312c04c312b44b11308495118845211544521100469124047f118c45911bc493128c4b112d44bd13b451f154057615fc58b16b05dc180c5ee17a45f317c85fd184061918405ef, 46017, 454, 290⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨294289, 0x140240104058019806801d007b02780cb03700dd034c0d4038c101046413604d011f04b014205ac187064019a065c19d06ec1e507fc20708281ff08002000828213081c1f907ac1f2080420708382140854211086c22708bc24309682830a902bf0b702f30c3031d0cac33a0cf432d0c8c32c0cd83490d643530d1c3310cb03410d4834d0d1033a0ce434d0db43960eb03a10e783a30ec43cc0fac3f90fcc3e70fa840810a04401118443111044a118848a127449f127849e126c4a112a04af12a4497125049612804a5128c4a4129049f12884ab12bc4ba13684f81488539151856515e858b16785ae16a859f164459c16ec5c417545e517945f3181462a191c64c, 45539, 452, 296⟩,
    ⟨298973, 0x20000000006c0400158068020009a02c00c403480e603f010d046c131050814c054c148051814a056015a05b817c06781a907341db07e420e08ac221087822608bc22e08b0231088822e087c229086c2300878223087022b08e025409c02920af82d50bdc3100ce033f0d3c3420d0433c0d103390ce03400d143450cf033c0d103500d4434b0d4035a0dc83860e843af0f2c3d30f683e40fc43f30fb43f20f943f60fd4411105c43f112846111a448312504a812a049d12a84a812b84a512d44a712ec4a6128048b125c491123048a125c4a412f04e6141452c152056815cc589165459c167459d1658599164c59116445a916f45dc17d061b190066c19e86811a20690, 45265, 452, 297⟩,
    ⟨300270, 0x3400a0000003000001000ec07002640a7036414806681b9071c1da075c1c806f81be0690162047012b054017c050c151055817c06701b207b4200087021e096c24d09702640980273097826909b424008fc25609c027209902810b1c31f0ce83570cd43280ce43220c9c3180bf42d10b742cf0ba83240c583380c4833f0d0c3650e2839b0fb03e310c843010d843c10e043110244010f103aa0dbc3850e843b40ed039d0ebc3fe10fc483126449d12e04ce13c44f713d04c413884bd13344d313504d61224485126c4bc12a04ba13d8536157054e159056d153856415645321478505143c54d15bc58417045e5185c65719e86961a686731a1468e19dc675, 44900, 455, 292⟩,
    ⟨290637, 0x200130098037016c08502440b903780e904481390518171060819f06d41aa07041a1061817c061415605a8152055c144058016205bc15805f41a506181bf07681f6079021d093c25e09502910a842a30a682ba0b882bf0adc2de0c3c2e40acc2d10af429f0a1828f0b28293098c2b30b5c29c0b783420d6832c0d1c37e0e503620e744000f743b40fb44230f883e20ffc4000f703a10eec3cb0ddc3780eac3bb0e543970f243e10f8c40f10e8466118447e12c04bb13104d9141c4ec13f850414204d913a04c8138c4c0130c4d3132c4bf130c4da12c04b612c84d613684db13ec52a148c54b15ac58e16805aa170c5f817885fe183c61c188062d18c0644, 44755, 456, 291⟩,
    ⟨293857, 0x180110084036014c07601e408b02ac0c103080ef03dc0ff046813b051815705c81820638199068819f06a01a2066c19c05f817005cc17605c817e064018906781be07941dd084023708fc25d09fc2870a202a10aa42a80ac42b90acc2b40b082bd0ae02c00b042c00ae82c20b042be0b182d80b642de0bb02fd0c4c3280d283610dec39a0ee03cb0f7c3e60fac3f00fd83f20f8c3d80f543c40efc3c30ef83b20ed83cc0f503df0fd44121048431112c4521174475122848912b84bd12f84c913944ed13704f913e44f813e44f413984d113584ce132c4c212fc4b913384dc13cc518148453a157c57d16145a016e45c617285df17a85e21804619189462d18c063a, 44515, 454, 296⟩,
    ⟨299015, 0x7000000d00b80660240099025409c03680ec042410c0404100049813004cc10f046815805a417f0640194068c1a407801d6072c1ba07481c606bc1a006801c507881fa0820202086823f098828f0a2c2890a0429d0a3c28e0a0829d0a7028a0a702b90b082d70bdc30f0c1c2f70c443190c4430d0cc03210c643000c5c3350d6437c0e603950e983c00f6c3ee0f903d50f503e10f483c40ea03cd0f643e00f883f30fc44141118474118c441112c467118846211cc47011dc471124849412744b713b44f513e84f013d84fc14004f413c44dd13604d113384fa142851b14a454114f855a16085a716a459616145b217005f217c45ee174860a1890654196866d196c675, 44158, 454, 297⟩,
    ⟨299134, 0x3802f016806e018c06201cc084022c07401ec0aa02f00ae02680a3033c0e7039c10b04ec16905ec17706341b307141cd06f81ae0678195063019806a81aa06a01bc07541e007501e4087823a0870202087823a08e423d09c829c0a2c2890b282fa0b7c2c50bd432b0bf82b50ae02e00b142960abc2ec0b842bd0ba033e0d103180d103aa0edc3700d903a20eec38c0e443d80f9c3af0ebc3f510503e10f5041910cc3ea0ec03d10fdc3e10f2c3f6106c40e102444c124049112284bb13b84e312dc4b313444d212e84b813084b812dc4ba136c4ea13804ed142050e13fc4ea13b050b149452c149c53b154457216145a217305dc17505d217845fb1830609187861e182c5fa17b45ed, 43872, 451, 304⟩,
    ⟨299912, 0x1000d405d01bc08002780b403000ca03680ec039c0e203a00ea03ec10e0474138054c16205d019406ac1b206c01a106a01a7068c19e06c01b307041cd07b0207084c22408d0244090c23a08f4242090424a094826c09c42820a6c2c20b542e00b882e90b942db0b802e40b802d40b502eb0c103130cc83460d843600dc03810e283800de437d0e143800e1039b0ec43bf0f383eb0ff83ff0fe040c103440c0fd43f90ff03f8100041f10fc44e114446e123849a12804a812c449d123048d129449e12784a713184d313604f31444514143050e147851613fc50614545241468532152056615c458916745b316b85bd17205dc17845eb17c460a184062318b464f198866d, 43623, 455, 297⟩ ]
  | 151, 136 => [ ⟨299245, 0x26017c08f02dc0bf03240cf039c111049c13f057c19b07081e207d41fa081421508682240900242091424408bc21007d01ea07b41fc08142250918259096025f09a426709e42910a8c2d80bf03410d783770e003790e0037c0d9034c0ccc32a0c5c3210c102eb0b782d50b202c70b182d30c2033a0dc43ab0f2c3dc0f9c3ee0fe442610dc464121049f12d04aa126446b10ec41810003ff0ffc403102840910383fc0fd83e80f903f71058430110c45a11b448a12a84ba13444f2143c529154056c15fc596166c5a516f85cc17a4604181c60e18cc6471934653197065c19b067a19c067a1a1c6971ae46c5, 50242, 456, 269⟩,
    ⟨299551, 0x15004402600b8067019c07c025009e02b80de03cc105047c144056c16b06c01c107841ce07fc208088424008a02260864230087c2360888222085822a0914242090823a092c258094425b09d828e0aa82c20b002ff0cc43410cc03370d2035c0d5833e0d7c3430d3031e0c502f90bb42ea0b9c2fd0bf03290bc834d0d6c39f0e703c00fc43e9108441311b8449117443810f045f11c046a111444510e042e102441b10104170fd840b106041f111041910b8413115045611a84a111f44b312dc50b13a451014ac52f15c0568166c58517145b3175c5d117b8611184464718ac65f192866619a06761a246701a746861a78699, 50009, 452, 278⟩ ]
  | 151, 137 => [ ⟨298248, 0x40030028006000000000000000000000003c01300e005301a408302440ab03780fb04d416406201a906d41cf074c203084422808e82560998263096c247097c22b08f422c085421307e820007b420a07f82200880232099c28d0ae82cd0c083150cf833c0d5436b0d8c3610d803550cd83370c0c2fd0bac2dc0b782de0b982d50ba82d10bd831d0d1037c0e203b30f6841710b0452119c477128c4a412cc4a6125446f117043c10a44240ff83e60f643d40f343ed0fac3ee0fcc3f41078431111444911bc48712804b712ec4d6135050614ac53b1540565164458716885b0174c5d7179c601184c618182462e18fc65c19c066f1a186891abc6c21af06bc, 50088, 445, 292⟩,
    ⟨295547, 0x60000000008406601a0064022409c02480c303c00f20410115047c15305c817a06981c707281e508381fe081821f084021e0914245096825d094024c09082260898240088021608b822108b824909542890a7c2a90b6c2f90bd82fe0c343090c483250c843260ca43210ca031c0c683090bf03120c143030c843140c7c35f0df83910f343e00f6840d106041b112c43a10844471110434111c43e10ac431106c40d10904050fd84120ff840010d8438111446e1188455120048312104b3124847d129049e12a44d713bc4fa14485381560568159056a163059b16e85e4180861a183c6231924636194c68019c06921ad069c1a3c6b2, 49787, 451, 281⟩,
    ⟨295067, 0x8000c015013c06101f40a3023c0b303080e403bc106046c11304801410584176063c19b06901da07701f308281fc08401f9082022f08c822d088822308b42450968267094424f09242690988272099827509fc2930a6429f0b582d30b102ca0ba030f0c7c3300c643200c6c3250d0032c0c7c3100c4432e0d1434e0d5836c0dfc39c0eec3d20fd83e90f883eb0fd43ee10503f7101c3f4104041610d044310fc4241078441111844810cc43810ec4411174460118846b119c46711f048e12804a712a04a812884b313604f113b84ff1490535158456015d859316845c6177060e185061f1880630191c64a19a466d1a1c68419c866c, 49525, 451, 282⟩ ]
  | 151, 138 => [ ⟨295539, 0x60078041012008002a00c703ec11b04cc15406381bc07181e407b0203083c21f08b022108c422e08a423008a423c08a822308d422a088c20307ec1f5088c23308b024b09b427e0aec2f30c383180c383230cbc3310cc431a0c6c2fa0c242fa0bac2f90bc83030c042f20b782f70c8c3180c843430d2835b0df03b60f203db1024433115c46e11d448f122047a11f846e117045710f84250fe83e90f4c3fa0fdc3da0fd43f5100c40a109042c10b443810f045011b047b12304a313484fc1480534152456415dc585166459c16a85bc17285d817b85fb181c60e18a0641195466319cc68b1a5c6ad1af06ad, 50111, 456, 270⟩,
    ⟨299779, 0x14012005401700900380144077028c0cc041013905a819506d41cf07801f407ec20b085c21a084821a08b023b0914254097025f099025108c421b083420007d81f707f820b088824c09dc2a10b443010cc43620db436e0dac35e0d4c34d0cc43170c443120c283090c182f40bc42ed0ba42e40bb42f40c183290d1c3790e803c60fcc4251124471123c4a712f44c312f44a71234475116442f10443f50fb43ea0f883e30fb03f8101840f104c41d10c043610f4449115c46511d049512d04d613e851f153457216705b217245e217d05f217c85f317dc5fc183c61618bc649196c6701a0c6921a686a31a8869e1abc6b2, 49857, 454, 275⟩,
    ⟨297054, 0x5c02c0124038022c09003cc0c403980ce03f811e050c139057017a07041c4078c1d20784205081820a081421208ec23d08ac22908c025108d8260086c25b08e4267089424b093828009c827e0a342b40afc2cb0b182d40bd83090c603050bf431a0c5832c0c683350c843340d0031a0c403040cb434a0d783540df03990f483d60f743df100841b101c3f1107c41b118c4121100418114c44410d041c10f04481128412105042d10f0456104844b111c480123845b11b447c129449b12044ac128c4e713a450b14645431554584156458916145c217185e417cc5fc188464d194464a18b86641a0868f1a1c67e1a846d4, 49550, 454, 276⟩,
    ⟨291608, 0x5019007e016008c03c00ee033011204c4102048413604e415105d019106641a8076c1df077020408882060828224081c1fa07ec1ec07501f308b822608a424c096426809dc27109fc27909fc29c0a382860a142990a4428d0a9c2b80b2c2e50c0c31b0c803210c683280cc43250cc43220cc83730d683530dfc39a0e483a60efc3a50f443e00ea03a70ef83c00eac3c60fac3ec106443811104581184466112c4461184456112442e114044a10cc464114444211dc49a11dc48012e849f12684ad125c47412804c912e04b713d0517149452c152857e160c59a17645ee17c8600182061a18a0626194066019dc6a81a3c68c, 49282, 454, 277⟩,
    ⟨290724, 0x3c04d022c0a302500a102d40d2042412804a811e049814905801610568168062c19d06b01b806e81c507141df07fc209084c20907d81e90804214085021208b0231093025a099827c0a2028209e427e0a4828509f027709f02920aa42c70b582dc0b8c2ef0c1c3160c9c3270c5c31b0ca834f0da83590d403680e2c3930e5c3aa0e6438c0e603b20f143c00eb83ae0eb43d10f883f80fc83e9101c432112044f1124457116045711c04721178444112c46c11d04811220481124849c128449c127849c123048a11e848412984c013544e9143852814e054715a858a16ac5b517505e217e85ff17fc61718c465d19dc6801958621, 49056, 453, 280⟩ ]
  | 151, 139 => [ ⟨289937, 0x9803d016406d02900c7039c1060478149059818306181a706f41d707b01fe0810208083c207083c20507f41f4081420e081c209083022408d823908f8244097026409bc27709f82900a9029b0a542970a5c2950ab82bc0b202bf0b5c2e50ba82f50ba03030c6832e0ca03310d2c3610dc437e0dd437d0e1037f0e203990e5c3a60f003dc0f943e50fb83fc1070420108042e111c446114444c1120446113444110c842f10a8418109c43110c843010bc44210f844e112446311ec49d12a04b2133c4e213f84f9142451014d4542156057216385a816e45cc17745ef17d4605188c63f196067a1a646a41ad46bd, 49890, 456, 271⟩,
    ⟨292171, 0x4027011805301d409a030c0ed048813c0588181068c1bc07181ed081421d0840213087021908a422108781ff07ac1e707ac1f307c420f081821e08c8239091425b09fc27c0a302880a8c2c20b142b70a982b90ac82d20b6c2e20bc42ee0bdc2eb0be03010c2c31a0c9033c0cd43600dc83730dbc35d0d883700e683890e683a40ed03d40f703ef0fe8427109c42b110044c1184460118c44c1128451112c455110c436105441b1054413107041d109442f1124441116c47e12504a712e04cd13745081420508144051d14c854f15b857d16405a816bc5c1174c5ea17f861718c464719b068c1a906b11b2c6c1, 49639, 456, 272⟩,
    ⟨291638, 0x3701b0092028c0ce03d80f3048014e05a418607641ae07581fe08102190890249093c24908f423507f821507e41d707941d407081d407601f2089822c09282830a4427f0acc2950a302a60a7c29b0b002eb0b7c2e70ba42f40bac3050c0c3000c8431f0c6c31c0c943290c983350cec3500ddc3810dc83940e6c3820e783a00ebc3cb0fa03e4101c41f10f4448110846211bc466119c47c112845c113842d10944200ffc40c0ff040710b0421110846b121447d129c498126c49012e04a212cc4f113b44f713e051c145c542157c56d16205b317045c917845ea17d860f189c6471a286aa1aa06c11bc46dc, 49334, 458, 269⟩,
    ⟨290171, 0x5c041018006601f408302e80d3040c100044011a049c1370558179063c185062818806841ab06e41f7082c23f086420f07d0219088421707dc1cc07401e307f8211084423e09542920a602a30a3028c0a2428b0a382810a202870a6c2b60b642f40bd83020bec2f90bdc31f0cec3400ca830c0cb435d0e9c3990e103640de03920e7039a0e183900e603ab0eb03a60f203e1101c400102c408107c44211904691184457116844b115843310d442c113c44d112c45711c84a712e84bd125049712b44a6123c460119448612c04bd12c44c913bc54d1578573156455c15c85a8177c5fe17b05ee17d462f1958663194c65719c8689, 49071, 453, 280⟩,
    ⟨290182, 0x1e008804b0168078028c0c603c00e303fc11d04bc13e053816b05d0188060418b064019706981b107281d907941e407a41fe0810200081c211085c1f107e01ff086022208c825b099827c09f427f09e028b0a142870a082980a8c29e0acc2c90b902e70bf830e0c683060c403210c803310cc03480d5c3690de43670df83850e483820e243a40e783a70e6c3bd0ee03c80f3c3d80fac3ed100440e10ac42d10fc44811504671194451115446011a845411604791204495124c4a912a449e124848911ec47f120c480123049112a04b0134c4fd1484526151456015c057216105ab17085e717fc612188062618d0645197c67919b468a, 48830, 453, 281⟩,
    ⟨290468, 0x5402a011405c01ac08902bc0c6036c0e1041011d04ac137051015505c4175062819506541a2068c1aa06b81b506cc1bc07441e507c01f908382230868214082c220089c226088822c090425809b026709c428b0a5c2a50a9c2aa0abc2b80b142d80b602d30b482e50bd82fa0bfc3060c8033d0d5835b0da83780e143890df83790dc83720de03760e1438c0e883bd0f2c3d50f643eb0fec4040ff83f6103041d10b042e10d4440115445d119846a11bc470120048a1254499124449612744a8125447d11f04851244492124c4ad13044cf13484e213fc51e14cc5411548572162c59a16ac5d317ac606182062018cc638191863f193c64e, 48574, 452, 284⟩ ]
  | 151, 140 => [ ⟨290420, 0x2200b002e02080c1042412704b8133053c18b05b417905901b3080422c091023508701f5081c1fc076c1e507881f8088c250095024a091c23a08b02200874212084024a09e429f0a8829f0ac02a10b302cc0ad42b10b182ef0c203230bec2f30b8c2f10bfc2d30b982fd0c743510e0036c0d983600d983590d5c3640e0c3ac0f88432113c46b1130436105841410603ef0fd840c114446c11f847110e043b10cc42a0fc83f110304131128440111c43010a042b10b0434116847812784cd144451614204f113784ed14dc58615b058616d85f018b464918b860217ac5ae167c59f16f861819dc6d11c14711, 49498, 457, 270⟩,
    ⟨291489, 0x58034011006001ec0aa03d011004d017706881b807101c407641fe07b41d5078c204083c219085021c090c23e0884212083c22d08c820f080421208bc24508ec2510a2028409b427209dc2830a902a80a842c40b642df0ba42ef0bd430f0c7831c0c903160c3030c0c2c30b0c1431c0d343570d583800e703a20ef83b70ea03cb0f903de0f74402108842b105040910c845c117c446110c44e1128426104c412105844310e041c1100462115844810fc444116c451110c45711b848312684b013244f41444522151454d154c558159c56f15c456c16285b017145e51820630197c6771a046991ac06ae1aa06a0, 49369, 457, 271⟩,
    ⟨297161, 0x20000000000c025012807702580c903c8121053418006b41e60858243097827b0a102870a4428b0a1c271092c22608081e207081b006941a106e01bd073c1ed085c24209a02870aa02cb0b9c2f70c4c3180c503080bf42ff0c3c30f0c3c3130c7c31b0c5830e0c1c31a0c8832f0cec3450d243420cf83420d2c35f0db43880e683aa0ed83cc0fc8420113c46d12044a312e84c0130c4b712a049911f845a10c84130fc03e20f483ce0f843e00fac404109043b115847212404b413344dd13e8510149452614ac52d14f854a1578575164859c16a05b817545e91814623190065c19ec68d1a806af1aec6c71b646dc, 49207, 456, 274⟩,
    ⟨290344, 0xb009003d016c077022409c025409d02c40da043c14205c4180064819506641a306dc1c6070c1d207581e807e0204080c20a087821d08b821d07fc1dc07001c007541fd084c233093426a0a102940a642880a102780a0c2990ab42ca0b702f70c243120c583110c3c30f0c443110c603210ca43390d1034c0d583630db03770e1837c0df437d0dec3910ea83cb0f743ee0fd4401105c42310904191084427112046411bc46f115844810d043a10d8437112845811dc4901284497126448f12004851204487121448d12384a5131c4db140851c14d45401504541153c56815f059c16f05db17d061918ec65719c467019ac66e19e0676, 48828, 453, 281⟩,
    ⟨288650, 0x3802e011805101f009102880b803840e903d8117044c126053414e05b018406641a206c41c807181c206f81b006a41a406c01c606cc1df07c01ee085820b0874223089423c08b82500924257098024809a026509a028909f42a00ac42b60b2c2c50bb82e70bb430a0bec3140bf430c0cbc30a0cf034e0d743690d4036f0db036d0d983520e3038c0e483a70ea43dc0f083c70fa43cb0f683d00f903ed0f7c4091048432114c44811fc47d122448811c849011e447011f847b1238479121c48011cc48611ec492124448a12c04b712d44d013144d613844f11434519151c552159c59416605ca17585f41850605189c63218c464b1918639, 48566, 452, 284⟩,
    ⟨291640, 0xd805d01f80aa035011604340f9042010804d013c04a814d05d0192066c1b907341cc078c1bd06bc19905e419906bc1d1077c20808c02470904235090824408dc208081421108ac245092425a09b029d0aa82b80b482e70c182f30b602da0b942e60b582d00af82c70b482f70c983680e6c3a90f583ac0e3037b0dec37c0d1c3310c303410dbc38d0f3c3fa10b043310543f90fcc40310443f30fa03f61044424106c4501204492123c46e11e047d127c4a512484b61248493126c47a11e847012604a012904ae12cc4da13904d7138c4ec143851e149453e154c58f16dc5c0177c5e21830629186060c1860636195066919bc66e, 48358, 455, 279⟩,
    ⟨289530, 0x5c030013c05901e408a02ec0d403c8108049813f0534150058816805d817605ec183062419706781ac06e01c507081cb07401da07641d6074c1e107a01f507d4206088423c08f0249096427209e027a09e82800a502910a3c2950aac2b60ae42c80b682e90be02fd0c403180c983200c903340ce43370ce434a0d5c3670da837a0e2839a0e7c3a00e9c3ac0eb43a70eb83b80ee43c10f203e40fd43ff102841a10f0444111c446117846e11b046411a447d1224484121848f12a84a612904a912dc4b212a049b12704a3125849712644b712e44c51368501147c532150855d15c458e16445b017185e817c8600188063219386511968655, 48094, 453, 284⟩ ]
  | 151, 141 => [ ⟨300810, 0x10000000000001500cc05a022c09802d00ef045814405b817306401cf07881e707ac1ed07f021a088c218087023b091c25d097424108f824c093824c091423008f825c0998261096c25b09d42920a542920aa42cd0bac30d0c403130c9c3390cec3390ca431b0c6c3280c7830e0c082ff0c3831b0c9032a0d1c3690e543b50f203e10ffc40d109442f10e8448118446111b047e11b845e1178451110c44810dc430111444e110c44810fc42f10c44301098421109042310f0456117846211fc4991350501146c53a15b85a417285e817945f618486221854614186061d18e464d194065819cc68a1a6c69f1a606941a986a4, 49056, 454, 278⟩,
    ⟨300626, 0x2001700a002300a0042014807402400d4042c140059818f07301dc081c229096025e0a0428f0a7829c09e025a08cc21d0810212081c1f307941e507981e807bc1fe085023209a028d0acc2d20bbc3000c0431c0c4831c0c403260c9431c0ca03320d203360cfc3200ca431e0c803140c783320ce83510d4436a0d9c3720ddc39e0ec83d90fec41710d044711a446c124c4a813184c6131c4be126447b11304270ff43fe0ffc40c1054417105c40d103840f10744271104470127c4d013984f6140c53114e454d158456e15f058e16d05bd17cc5e6180c6031870630192c65e19b868a1a386aa1abc6c51ae86aa1a54693, 48903, 456, 275⟩,
    ⟨287857, 0xb4054017405f02100af03340e40434130057819106f81cc07641f5082420907981ce07241d9074c1b2063019d07181e307781d307381e1084821908201f708142220938269096c22f086423309902830a5c29a0a382ac0b8431d0cd033e0cf833e0ce43390c983200c703120bf82fa0c3c3270cc83260ca03330d543760e243890e843be0f3c3cb0f2c3d50f743e60f403bc0f1c3f1103840c1024421116049b12bc49b119445411e44ae12bc48f11ac44a1120467120447f11904431148472125c4a012944b413304de138c4f213d84f613a44ec13c0519153c57e162459f17005e9188064d196c650198c6871a58696, 48643, 456, 276⟩,
    ⟨289543, 0x2900ec06f02580c903b810f0488134054015e05d416e0600182063419d06a41a606e81db07e020407cc1e207501d807301b407081d707c021308401f9081823509382470894214088425409f027e0a142a30b102e90bf42eb0b9c2e90bd02ee0ba02ee0b942f60c7433e0d3c3650d243440d203510d903520d3c34d0d7036c0df43770e1439f0edc3d00f3c3cd0f503f0101c40b10183fe0ff842810f8443114c454119048411d446211ac478123449611e046611b449b12dc4ae12c44a412bc4ab12a048211b047312584b413044d513ac51a14e454c15c05831610594169c5b817485e8180861c18ac6551a006a51a7c69d, 48342, 456, 277⟩,
    ⟨289531, 0x3002201a409803380ec03c410f04a814605481580560156059816705b418a06601ba07201d507841db07701ce07281b806c81b506b41cc07681e6084821508d824b092025209442630954256093c25009fc2890abc2c60b282e40b882e90b982e90bc42ee0c1c3020c383200c8033b0d1c3550d603560d703610d783550d583680e0439e0ea03a60ef03c20f383de0f443cd0f583d80f843ed0fd03fc1058439113c47811e447e122c4831220471119046511cc488121c49912884b2134c4c8132c4c312b84b51290490120847f122c4af13804f3145c51f14d856f15fc59b16845a517045db17c05fd183062a195c6841a3469b, 48087, 455, 280⟩,
    ⟨288610, 0x3804d00a805d02940c103d0104043412f05581550580161054815305c017305ac18d06c41a407281c406781aa06f41ab06581ae06a01ae07301f107f421f0858216092825808f823e097025a09a827209902760a642aa0aa82be0b0c2be0b802d90b782ea0b8c2d60bb43050bb83080cc03450d4036f0dc43600d9c3740df437b0da835c0de03930e883af0f043d30f6c3dc0f1c3c40f543d40f703dc0ff04021030429113847111a046e11c448c1224482122448c124c49b12b04a5124c4b613084c313204c412984a812cc49e124c494129c49e13284ed1410529150c550161459415e459217285e617bc5f9180461e1988679197468c, 47850, 454, 283⟩,
    ⟨287544, 0x12009c03d016c074025c0b90370100047412f051c152056416605ac17005d017405d417c060c189062818a063418f064c19e06941a806c81ba07201da07b41fd083c21f08bc240093825b099026b09cc27c0a002890a4c2980a782a80ab82b10aec2be0b142cb0b3c2db0ba02f30c0430d0c7032d0ce83450d5c3600d943740df83860e2c3910e643a00e8c3a90ec43b20edc3bb0f043c80f303cf0f5c3e30fa03f510204171098437111c45811a0474120848a1234498127c4a912d04b512e84c013084c1130c4bd12d04ac128c4a512904a412a84b012e84cd13984fd146052b14fc55915bc58916785bb17505e617fc61918dc6491940653, 47584, 453, 286⟩ ]
  | 151, 142 => [ ⟨0, 0, 0, 0, 0⟩,
    ⟨302449, 0x90000000000000000000000000000000001200f8050017c09102e40dd03f8119054818d06c01c60778218097c24b090424f0980265097025b092c24d091c235086820b08a421107f821b086421c08a023b090c25009a02840ab02c50b4c2ec0bf03200d083370cbc34a0d9835b0d283540d3434c0d3432f0ca832e0cec3260c183300d3035b0db437d0e843af0f203d30f703fa106042f111446c1288495120c493121448611dc46811e847311dc4711178455112c435101841610b441b10b843f112c45711a048d128c4cf13d44fe1474558160057e16405bb17745df17b0604184062d194065519406671a1068d19ec6801a7c69f1a6c6a01ab86c1, 48577, 449, 290⟩,
    ⟨292897, 0x6404401c00a1037c12c05dc1bc07d0225090c250099827e0a0c26308f421507f01ec07241a80630182063c1c507881e407a41fc0840225086c20e0878224087c214086422b09002740a842c90c183470dd83a20ebc39f0e3c3a10ec439d0ddc3400c402f50b8c2ad0a1828b0a782d60c543460d7437e0ebc3cb0fa03ec0f883f5102c40c0fcc3f10fe8402103c40e1070436118448212844c112d04b312e44bb127445f11004261088428105c414108843b117448212b04c9140052314f853d14dc52e1490518140c4fb13c84f5143c532156c58a172860018f06721a8c6bb1b106c11af46b51aa46a5, 48392, 461, 267⟩,
    ⟨289102, 0x5402a014c08603280e9048015005dc18f06801a306481930618182061418706741a807081d007941f307f8203080020c084020e080c1fa07941d006e41b9070c1ce078420d08b025209f82a50ae02ce0b9c2f60c1030c0c3c30b0be82e80b702d50b802e50bdc30f0cd434f0da437c0de837d0d9c35e0d3433e0ca832a0cbc3290d3436c0e303a60f3c3f01018418108042c10cc43c1120445112444010cc4221074414105442b10ec46612444be135c4e013504cb131c4a8124848211b045d1198478120c48d12884b513444f8145853314c05451514552158c56a15b857d167c5c417e062b193c65e19e06901a8c6b1, 48084, 457, 276⟩,
    ⟨287177, 0x1b014c08f03140e703dc1010428108043811e04e414e056016505b819c06e01bb06c819506341870648195068c1be07201c907301cc07401e107b01f607d420b085022008c0239092825509c42840a302910a482970a742ac0afc2c80b102c50b002cc0bc83150ca03240c943210c7031c0c983250ca03390d0434a0ddc3a40ec03b50e8c38d0de03770e1839b0ef43d50f743dd0f88403103c40a10083fc0ff840c1080434111446a120c48b123048a12244841220488122c49e12c44bf131c4c1130c4ba12dc4b412944a212784a412a04b813384e013ac4ed13ec523157858b16a85b116d45c717645ef1804625191465e199c662, 47833, 455, 281⟩,
    ⟨289148, 0x10000000000000000000000000000000000000000000000000000000000000250150082025c0bd038c11504a412804b41480544155057817405f818a062c17705d41810610177060818a065019c07201e707881e307bc1f007d81ec07c81f4084022008b824509a82940a7c29d0a802b30aa82990a682900a0c28b0a802ae0af02de0bd03170cc033d0cb43220cac3250c383010c5c32f0d003620e203a70f083d00f2c3be0efc3ae0e543890e5039d0e943c40fa43f60fec4091064424109441b105c42a10e0444111845e11c4483121c49412c84bd12e04c2132c4cc13284d112fc4be131c4b412ac4b012fc4b312d84cd13804d513a050514785341538563160059f17185c517385f3184462218c065519d4677, 47582, 437, 318⟩,
    ⟨287174, 0xa0098044019409d033c0f00438134052414e05401500544154055416105c817105e818c064018e05ec17c05d017605dc18306841a806f01d307701e807c82050864238092425a09b425b09882740a002920a282890a2c2980aa82b20b142b50ac02b40a942ba0af82ce0bb82f70c3c3150c8c32b0cc034a0d4436c0dcc3740e3c3910ea43ba0ed83af0e6c39c0e7c3b40f183c60f643d70f683db0f4c3df0f543df0fd84031068428111445e11e449012244971230489128c4af13004c513144c8130c4c9133c4d913304c213004b612cc4a6127c4a512c04bb13584fc1444528153c56c15e058b16845b017185db17d861618e465319b0679, 47321, 454, 285⟩,
    ⟨287582, 0xc01d00c404c019808402d40e2041c13005181510548157056015f0574160058815a05b817b063818805b0160058c16a05f4187063019206b41cb07941e907b41f408342310958253097426c0a082900a6028f09f427f0a382a80a942a90aac2b40a9c2b50ad02af0a982c00b582ec0bdc3160c8c32f0cc43410d6c3530da437f0e8039f0ea03b90ee83b00ebc3b30eb03a30ebc3ca0f843d30f183d60f443d40f803ed0f843eb1030440113044f115846611c848e12884a0123c4aa130c4dd13584d3133c4c713304d6135c4d113304c9132c4c112d84ab12d04bc13484e7140451914c455215a057d164c59f16d85cb17ac60a18cc64e1958657, 47054, 453, 288⟩ ]
  | 151, 143 => [ ⟨285401, 0x2800000000000000004001001d012c06f02d00f804c816606881dc07b820d0860215089c22408f824f0978275098c266097426609782430928229085421108001f607941f4081821108d4242098027b0a042890a3028d0a5828a0a082890ad02c10b1c2e90bb02f80c002f80bc82f60bc42e80b842d30bc030a0ca83630e5c3c10f68406109c430111845811c047c122449c12704b412e04ab129c4a3125c471110c42210003cd0e9c3850dac34b0d583630dc83a70f183d90fc0401106442c116847612804d013d054415a059317045d917c06041880613183861117b85e217545ce17285c817505eb181461a18c0638, 49171, 455, 276⟩,
    ⟨294010, 0x4000000000000000000000000005c02200c4043018c08202a80cf03d8125054417406641bd0778201085022608d02480928248091c24d093824f0924249093425509582580978260099426809d42810a482920a5029d0aa42a10a702900a3428c0a0027309f02800a002890a3829b0abc2c10b402eb0be83100c9033d0d603760e2439f0ee03df101441d10c44481180471120c487125c49c126049512604901228474116c44710d44160ff03eb0f5c3cb0ee43ad0ec43bc0f003c90f603f0101441c10d045311bc48b12b04ce13e05221524573165c5bf17945fa183862018cc63518d063618c863218b462a18b463218e863e191c647193864e, 49036, 450, 287⟩,
    ⟨296987, 0x1300cc02e00bc02c00bc02e01c40bb03c8129059c1ae07601fa07f81fd07e4201086c22b08f026209c0279096025109602390848201087821508b8249093c2720a202a80aec2be0b2c2ba0ae028109f0283098426b09e829f0a8c2ad0ad02bf0ae82a30a4c2920adc3020c683240d243760e403a40ee03a80ed43c80fcc405107443d110043b118847c11e048812a04ae127448d11dc45d10e442a106c43110c844c112042b10403f50f943b10e5c3a70f3c40010c046111e848912bc4af13184d6138c50114b855b15d85a016c45c817845fc184c638197867619c4665192063618cc63618d464219ac6711a0069e, 48591, 457, 274⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨288806, 0x8404f012807f03300ce03d813204cc11e0558152045412e0508153065c1cd070c1d608a0244094c27e08e022b099c2600994260083c1c0073419c04dc13504c8128066c1f508842590a7029e0a602c60ae02da0d143310c1031f0c582fa0c5031d0bbc3230d1c35e0ef83bf0d8c3540ddc3830dec36c0ccc30a0c5c2d10a5c2b00af02b10c203730df43de10f8430117849711d849b13344b4124448c1158427115c46410d043610e0458122047f114047312b048412544a1117c46a11bc424107043b10f443e121c49d129051415b85b017a45fc17c8602183c5e416f0596159058c16f05b917a062318e465a1a4c67f, 48016, 457, 276⟩,
    ⟨285328, 0xc029013407501f80a40340111050014a052818006841a306541a606b01ac06b419f06f01c407081a1070c1cf07c81e207601d807441dd072c1c206c81cc06a41a606e81e507e820508a02500a0c2940aec2d10b942ed0c1c3100c5c3240c383030bc03050ca43150c403210ccc32e0c8432c0cc033b0c883160c943420cd03230c8c33c0dac3740e8c3aa0f4c3ee1038405109844510cc42410484301080421101c41e106842c10e044c117446e122448d12b84bc13444c1129c4ab13004a1129c49e12e84a4126848e12c04c512f44b512d44e3136c4ef134c504143453c14e855b16285c317945fb18e06681a806ad1ad86a8, 47836, 456, 279⟩,
    ⟨300528, 0xb405b011c049014c066020c0bb02d00b402ec0bf039c0d603a80f9047c14506041c607a4232094c2810a582980a9427a09a02520918219081c1e107101b306c41c507601f9087024408e025009d4253097825c09b025c0a202b00b303050cac35c0dcc3970ee03c50efc3c40f183ab0e4036a0ce83060bf42f50be03230cf434d0d443840e0c38f0e783940e6c3940ec03bc0f403e80fe842b10e847d12844ca137850a148052514344e912fc47b11ac44610e842e10c043110ac44e112846a1198483128449712a44b512f84c413f84ff143454716185b717c8639195867a1a1469219d465b195c63a1934646194863b18b06211924660, 47560, 454, 284⟩,
    ⟨291785, 0x400b803f019007d02880d9039810804a0131055c17205ec16c05f418b05a815e057c152052815d0594189066c1ca07701eb07f820107d01ee07c41de076c1c707a0212087424409b428d0a842c20adc28a0a7028309f02800a4c29e0a802a40b202d50b683020c3432a0cc43330cbc32e0cec3330c7431a0ca83440d243650dfc3970e903d80f883df0fac3c80ed03ab0ee43b30e943c30f9c3ee1010420110044e118845a1138447111c42910b441c10dc460118c4a013384d013444f413a84ed13984dc133c4cd13604c512cc4cf138c4ea13844fd1444512147852114b453a154c569163059d17305e017b861f18fc65619786781a5068a, 47297, 454, 285⟩,
    ⟨287174, 0x17009c03b01980b403bc104042c11a04a413b051c15405b417605d81660594166054413e04cc148056416905fc19006ac1bb070c1af067018f064819a070c1fe08e025c09c828b0a542940a1427109a027909c427009a828d0a2429b0acc2cd0b882d00b082b40acc2b20ad42b20b042d70bc831e0d7c39e0e9839f0e3c3760d703510d883740e3c3a90f183eb10144050fd83d50f1c3b70ea83b30efc3c10f503e510284181088428109843c114046d11e447711e847011d448f12804d11390506140850414104f113744c613204c512e04ad12e44c5134c4cd136c4e813a84f313c051b151056d163459f17205d417b860818b46461964671, 47020, 454, 286⟩,
    ⟨287293, 0x3d010407b02500a8032c0f1054015d0550131052415a05a8191057813c04e815a062c16b056c14004e816005bc18a05c416b05dc1a007581ce07341ee082422e08d4243091c2790a6028309dc28c0a6029f0a942a40a902640a202b90b302a709e42740a802d50b702b40acc2ba0bb03390cf033b0c483340d9039c0eb43830e043960f143d20efc3d00edc3a40f2c3d20f543ab0f2c3d00f2c3c30eac3dc0fe03f60fc43d60ff04261124462115844d115448312d84df12f0485123c4e214244fa13744cd13444e7144450c13484c112c44d113844c3131c4a9132c4e7140050e146054b159c57715b458617205e81858616186464019746a5, 46758, 455, 285⟩,
    ⟨287808, 0x4001600b805c02100bd03680f1048c1410540150052417305a815c05a414e05a817a057813904d4156052c14f05a415505c418905c819406d81c306f01e6085c21208ec25f094c2650a0428609e828d0b202990a642a80adc2b10a7029209f429e0a742870a782ad0a982c80b142be0b6030b0c102fd0d083620d8837f0e4c3900ed03b40ec43c10f603cc0ef83e60f6c3c90f183b80ea83b60f503b80e983da0f9c3d80f7c3f6101c41110704291108485120848612904a012c84ce13444bb13584f213604e014684ef13a04de13784dd13744e513004e2136c4c013284e013d450a14745111514574162c59416b85c517ac617186464a195466e, 46502, 454, 288⟩ ]
  | 151, 144 => [ ⟨274976, 0xc001000b00b804400c8029006c01e013407c02540b303840fa044c111045013c06541db08f82ae0b6c2de0c383250d0835e0d7c3440d2c3540cb42e90a4c25c08ec1eb068417305b4161059415e054414f0528117044014a05e81c3084c2370920244084020709442aa0bc83390d983ac0f443ab0de43920f3042911f44a012b04b4122445b1114441114445e117446511e44560fec3d80f5c3c30ef43c50f043ba0f543ac0de837f0e043970e7c3b00f8042010d844d11bc47111a046d11c8473124c496121448d1270495123c48111ec49c138851214e055815c859a16e85da17b860c18ac65919fc68819f4675, 48958, 456, 274⟩,
    ⟨279175, 0x2005002600d0044015006201c808602a80d103a8102046c141057c17006401a406f01dd08142200924251097026d09d826f096426e09d42830a1c27109b024d08b8215083020208081fb082c21e085c20f07f8203080c20f0848235094c26509a02700a0c28409f42890a882c70bb02f90c583300cf83420d6437c0e743ba0f6440910a844610fc4421138458115845b11e44781210471118c45810f041b1034407100c3f00fac3d90f183ac0e5438e0e7039e0ee03c30f683f9100c41510a444c117447e12784b7135c4e713f850d149452814d455215b858816585aa16d85c817245d7178c5ec179c5e417d05fe17ec5f5, 48944, 455, 277⟩,
    ⟨289890, 0x140000000006006c04301ac08402580b503941260540172061419e0718206089021e085022508f0251092823f08f02470924240090424b092c243092026509b8261095825d09c42850a3427c09d827709cc27109f427909a4257093825409a427d09ec2740a102a40b0c2d50b882fe0c883450d8c37c0e443aa0f203e8103442a109442210d445611a446b1184452116446911b0469116c44d112444c114043e109440d10084060ff43eb0f6c3d00f343d80f803db0fa83f20fb840010bc45711d449812d44d71438540155057316605bd17885fc181460b18085fa181c613184460c181c60b18a063518d063118dc641, 48766, 456, 276⟩,
    ⟨295509, 0x10026013404100f405b01bc09b03300f7043c14905f81a107401d007481de080c219089823208f0254092825e092423f08f022a0900267096826409642710a502960a042940a9c2a20a5029809fc2720a0c27e0a3826b096026609b025b09bc2690a182a90a982f00c383140c4c3360d1037e0e083850f283d80f903ec103c42c110043e11b848211d446f1218485122447a11a0480118443f110842a0ffc41610284181058421106440610283f60fe03f7102440710a8445117c45e11ac47a12504c1134450214bc55315dc5a517445e717f45ef185c63518e063318ac62b188463718e4642192865519ac66519c866f, 48400, 457, 275⟩,
    ⟨300335, 0x70138045018c06a01d409802b00d903880dd036c0ee041c133055015f05a8195066c1ca07181d7074c200082021a08b0243095c25109002160860228091c24f09642680a042890af82af0bf02f60c103140b902fe0bbc2db0ab028d097426c09e026a09e0269098c28f0a442a90b7c2ff0ccc3540e0c3c10f943f5104440e105440f108441710c844010e0444108443e114444e10c8415105c41b10184200f8c4031038403109441810ec43f1154447116c45c11f849d12804a112804891284496125c4b613444e413d84ff1480553157858b16545b517ac605183061d1888609185062c18c065319546691a2065f19d86691980674, 48031, 454, 282⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨286352, 0x68039019006602280b403500ff048814304e016d05e4185064418905c018507181b606f81c806d41ca077c1e806ec1d5077c1e6084020208841fb07a41be06bc1a1065c1a007001ed083c243096027a09d02840a702d80bf03160cb83450d103470d643440d183490d5c34f0ca83170be82ef0bb02e60c1c3010c5c3110c143040bd83110d0035f0ec03e01128451113845a11dc4721178468112844910ac43010003fe0ff43e20fc43e90f7c3f3107042f111c47812c84ca13e0506143051713f0508145c519142050313f44de13a84de12f849511e04641174480121449b132451315745af17e8613196069c1b4c6ec1be06f5, 47514, 456, 280⟩,
    ⟨296074, 0x1300ec06d02bc0f8052419b075021308f4251093c253090822b08341e707501cb07581d807c021008d425d09b4273097024408181c3060c14c04a0112048814a06541e909042910b8c32a0d6c37a0e1c3960e343840dd036f0da03660dbc36f0e2c3a50f043cc0f4c3d60f0c3a60db03270b8429e097c23b08e824f0a042ce0ca038b0fc844311e84a212f84c312f04b01278493125849d12a04bb13484e913e0507143050b13e04d612a047510e83fd0f3039d0e3c3920ed43f010f049913c054816045b617285c0169057c1590547152055b16505e118dc6821b106f51bf46eb1af068119005fc17505c0, 47404, 462, 269⟩,
    ⟨299624, 0x120074039014404a010404b017c06b02540c2041414305fc1ac07101dc07a820b08e42610a042880a1027a09a4240087c223083421207fc1ee07141ae069c194063c19206bc1cb07901df07c822209842a10ad42cd0c0432b0d0433c0d343550e643c30fac3dc0ea83a60ebc3980e1c3570d443740dc836d0d1432f0c503120be02ec0bd43120cfc3440d283470db83ab0fb83f4109845711f44a312c84b413084ea147452e14c450f14204fb138c4c0129c49a127048b118444410a04110fd43fc103c41f10d044611a849612f44ed14c857a16b85d917bc610189462818d064c19e06921a786a61a6c686199c64a18e46301850612, 47132, 456, 282⟩,
    ⟨297752, 0x30010006c04d00f8020014c07702500be02f40bc037810e04ac13205d81b5070421e093c23b08dc2220880246093420506d81bf07e820707601b4070820007f81ef07501ee08541fb07941f7082420a07f821709a82be0b7c2cd0b603070ce43260c443080e0c3c00ef43740d8835b0de83790d803370e303a10e7437d0d7430e0ba43060bbc30b0d943980e403610d203560e683ee0fa040911984c1126447611c44b2130c4ae12344b4140c51913484bf136c4e81300497120847c11c843a100441e116445d118c46111f44c013544db13704ec13f4510152457215fc5b617e862c199866118ec638191c641189462c18c8639197c667197465c, 46780, 454, 287⟩,
    ⟨291484, 0x3004e001803b000009b01240e2020811502e813803ec15b04e81570500150055414005a01400654145073c13b0768144083415f081415e076c17b06fc19a07981fb0840231091026609a0262090025a089825a09042a809d42dd0a5c2ef0a542e609f82c709542d10a3831e0b1433e0bc034e0c3431f0ca42ff0d0430a0e583370ecc3480f0437a0f2438d0f603980f3c38f0f483870f5c3aa10603ea10403f1108041010883fc101c40910204471168494111c4b311244e4115c4df109c4ca11404ef12884eb12b84e813a84ea13784d513a44e713f44e314384d8145c4dd15284f615ac5091668534169055b17545b018045c9182460218e065c19a8649, 46486, 452, 292⟩,
    ⟨288695, 0x40050017000c00900bc04101640c5045c14105c819205fc16504f0102045013304d416c06b4198060418c05681110404117050018e06e41be07a81de067819706d01b107c824409702770adc29d0988269094c23109842aa0b582f90bc02be0a7828a09182520a3c2b00af02f00c282f20b882d90aa82ae0b6830e0dbc3bc0eac3a90eb43880d903660e3c3c10f803ff104c4060f8c3b70e8438e0dc438e0f9440e108c4050fcc3e20f383bd0fa041e114048012cc498123849111bc46a12384a5132051614b051213f84d0123c49112c04c2142054414e852c14904e3128849a12484aa13cc52515845b4169c576162059115d0586174060519306911ab06a7, 46228, 452, 293⟩,
    ⟨287579, 0x4801d00ec07302700b3034c11004b813d0528149055c16f057c15805a0160056414f05381510554142052c15d0570169059817106301a406a01b5074c1f4082c21108a8248097826b09e42830a842a50a3c2af0acc2b20a7029c0a642b10a902800a3c29e0a902940a782ae0b302cd0b382ed0c703290ca03410d983930e303900e9c3d40f5c3bd0f1c3df0fa83d30f103bc0f643d20eac3aa0f0c3c80ec43af0f143e80fc03e10fb841f112c441110c46112504a2128c4a313084de133c4c913484ee13844e013144e413ec4e013204d213b04f013ac4c6137450513c44d6138050d149052e14dc559163059f16785b517cc617184861d194c66a, 45999, 455, 288⟩ ]
  | 151, 145 => [ ⟨281426, 0x280130055004c01f0000000010405d01700b203cc10f054819606e022509a428209e026c08d421508a01e307101a305f415804400dc03540d4043c13305c018b077c208097c2940aa82c40c803370c5833c0ca83580e2038b0c6c30f0b6429509a4239095425409902620a2c2640aa82b70bac2ee0cfc3020d643ac0ecc3c50f3c3c20e083810c903050d183580d9038a0e243a50e683d4105445911fc49513404dc13884bc132c4b51330491117842910203f20f243a50e103700db035d0d103450d8439e0fe043911b44b2141456516a85df181062c1978658190461d17d85f017745c515e854414d456a158057115c455b15e85aa, 48562, 453, 281⟩,
    ⟨276451, 0x400000000040060032016008502f00f6049c15c06181a607041d807c4204085422508e024f095025c0990265099c26709a02630978257092c24108e022c08ac2280898221088c223084420608181fe07b81e807b41eb07701e507d41fe082c22709282680a242a80b442fa0c743450db83970ec03cd0fa83fe101440a108842d10a442d10d042e108c42a10cc43010dc447113c450112c44a111043f10c442210604050f943c80ed03a60e5038e0e643a30ec03bd0f403de0fb4401105042f112c46a12504bf13a450a14b0549157057115f0587162858e1654598167059f16b45c117485e717e060a1864623, 48681, 458, 272⟩,
    ⟨286470, 0x2001900d405b01e40a503200ef0434126052817106581b507341e507dc2030824209089823c0910254099827b0a482a40a902910a5427f09c025f092824f095c25308c821e084820b083c21a0870242093025a0978250097025f098826909e42980a9c2b30b242c50b842f40c3432c0d383830ea43c90f9c3f8106842710b4442112046911f048011f847211c846f1188467119c46f118844d10d841210203f10f6c3c90ee83ae0eac3a80eb83bc0f303e10fec4151068437114846a121049812dc4cf13a8502146c53d154c57216645a916dc5cb17985f817fc60b186061f187460f1838619189062b1898630, 48586, 459, 271⟩,
    ⟨293597, 0x600000000000000000000500bc023007002900e0042017c09002900d3042413a05c418d06701b807881ef07d020a08882370914234087022608d026509b02750a242930ae02af0a2c26809ac27e09bc26a095c259097823d08d424a09c026a0a0428709b42880a0028c0a3c2930ac02d50be43020c183220c483150c7c3250ce833f0d983840ebc3d70ff441210c8448115846411d448a12684a211dc46611c048b1240467111842510703fd0f1c3c30f403d80f543dd0fb83f81048413104041e10cc45f120848611d4480127449e12c44c413905261528579163c5b117285dd17b05e717d8604183061418446181864635192c653196c6741a60690, 48187, 450, 290⟩,
    ⟨299728, 0x2000003300c8055018807b01e40a002c80bb03240e103a011304a014405d8163060817d068419d072c200087c23408f4257099424b090421107f8218087026009e42a10abc2ac0ab02800a24256097026b09c82940a9c2b60b002ce0b4c2c60ae829d0a642b10ab42dc0b8831b0cc03520d543550db83430d483450d683480ddc39a0ec03d7100442110a8443113c42a10e842d10b4450114c48211f848411d845910ec3ec0f903da0f5c40a1028447111c47411d847211f447111d445511bc48012884a6135c4d5142850014c45321508553158c58016005a616905d017505fc17f8621188c646196066619d468819d067119d866519b066c, 47798, 453, 285⟩,
    ⟨303589, 0x40028000004402b012007e023807c02440a502ec0c9035c0fd040414005b017206681af07501d907e4218088025509b026a0914244094022f08882140844223095c27e09d427a0988256096824e093424d0a642c40b542f20b942e70b542df0b882d70bf83140d0434f0d5434c0cac32a0c143020c703290d283510d8434d0d4c36e0db03920e9c3d20ffc443120046d12604a4124449111ec49111e448d127846e117442510303e10f203ca0eb43da0fdc4211144468123047012604af12b84d9139c50a1440531153c537153854515a457d15ec59515d059c164c588168c58616f45d4183063c18ec67b19f46ae1b1c6c91b846d71be06d2, 47473, 453, 286⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨284345, 0x200ac03a017007001fc09e02e80d8038c0fb0448140057417806541af072c1e407d41f408541fd083821a082821f084021407e01ea075c1b1061816205581580570156053c17d06b41b4072420808c82520a382e70bd43270d203450e043720d5835a0d1c34f0d043420d1033d0d303570d083390cb831d0c4430a0c442fa0c7c3000c703240c5831a0c543210cf03500e203b10f083fb1098447116045b124849f13184c513304ec142c4f113584de12f449a12144591124430107441f106841d109c41910ac43d111847512184b213404f6144851614c85301518559158c57b16405ad17185e017d86001814612183061317c85f0, 47071, 456, 282⟩,
    ⟨293037, 0x1b009c04e020c0b803200d60440148058c15e061c1b307b81e707801e307d821f085422d088823a088421e08a420707981c6077c1d6074419b062818406881b106981d007ac21a088c235091c26c0a582ba0b5c2f60c803340d343750e083880e903c30ef83920e4c3800df83720d4032c0c543310c7030d0bc43040c283180cb431a0c7831f0d683660e343980ed03e9109445a115049012a44e613c04f813b84e513d84e313504ba12ec497121447811cc4631188456114843410c843210d444f112c45f11b84b413284f213e052b155c574164c59216d45b317985e017f45fd185462a18d064018b46471948665195865f, 46928, 459, 277⟩,
    ⟨297420, 0xc00bc0590198065017c05e016806e02640be03b810a04bc14b05ac19106e81f5086423b08fc24c0914235087420807d81dd07541c407241cf07581d307781ee07c820307f41f907b41f0080821808c0247096c27009f02960ad82da0c383350d583700db436e0d703530d643740e343850e603840dec35a0d3c3480cb833c0ca83340ca03340cf43450d8836b0dcc3850eac3cf0fe841210f845611d448c12684a712844a512ac4b8130c4d313844de13544cb131c4b6128848f11f047a11cc46e116c450112845511a047812544a312fc4c913744f8149855d16285c417ac60c188063b192c65e198c656193464018e462d18d063b18d4623, 46558, 455, 286⟩,
    ⟨294157, 0xa403b0154052016005101ac07e02ac0d9045813004bc10e039c0fc049816c061419205e818106341a806b81c107241e107541ad063c19306e01d407d41ef0810213091c24d090c21107e82020894237096027909f028d09b427109c82a70b3c2e90c003170bc42de0b2c2f00cc03600d883320c6830c0cd83440da43640de03740d643360d003670ed83d80f0c39e0de83970e883b50edc3df101c43b10844020fb4424119047f12144771174441116c46f125c495128849d128c4a112844971278492126c4ac12984b812dc4d013644ef13944e513e051e14b052c1440508145453d15b059b17105d517b45e417405bb17185eb188063819286501980651, 46222, 453, 291⟩,
    ⟨287836, 0x300f804b017406501f40b303b412604f41350524154053814704b813804fc13a04c412a055417305fc187058016305b41760588157059c18d077c218088022a08cc21707a01e0082c24a0a382950a682a80ab82b00a6429309ac2710a3029e0a7c2940b0c2db0b682be0acc2cd0b402ba0ac42d30c083220d8c3900e443920df836c0d4835e0e283cb100c3e50f743e90f943cd0ec83b70eb43b70ee03c60fbc3ef0fb03ec0ff8402104043910e8425107c44011cc49312d84cb134c4cf128849512884be13404db13e84ed13e04f613b04e213b84fd13d04f713984f3140850413f04f414245311548567155c56616585c317ac611186c64118e065e, 45982, 454, 290⟩,
    ⟨286736, 0x1800cc041013806a02ac0ef0444117045015305ec147048c14205e416004e81480588178057413804ec14f0598154050c15e06201a9067819f06b01b707641ed081422408982540a0028709b425f0a502ae0a642880a982d60af829a0a4c2820a682a70a202700a6c2e80b3c2980abc2d80ba42f00c303280cb03710e8c3850d9c3920f143b30ea03d10f883e50fdc3de0ee03a90f243c60e3439f0f543e00f1c3c20f683c80f303fd102040b10ac46f12584831208489128c4c812d84ad12d44f3145c4e113004ca13a04e212d44ad133450413e44cd13c050613f44e413444dd13a850f1488537157c56115f459f16a05ba17185f518c865e1934628, 45744, 455, 289⟩,
    ⟨288599, 0x3002d012c06e02400b1035c0fb048013d054015f058416b05ec17305781530560162059c16605901650588158057c16e05c816f05d418a06c01cb073c1d807b421c08d024009342710a2c2980a5c2b20b2c2bf0a8c2a20af02bd0a9428e0a742a50a5c2930a782a20a5c29e0ae42d80b982f10c4032b0cf83560de43870e1839b0f0c3d70f5c3d60f6c3e00f783d80f583ce0efc3b60f043c00eec3bf0edc3ab0eec3d80fb83ea0fcc41b113845f1194479128c4b012b84bf13984f313844d813804f4138c4ca12ec4c713244cc13344d413584d313504e413d04fa1408504143851e14b453e154456c16185a617205e117d4606187c62f190864b, 45525, 456, 288⟩ ]
  | 151, 146 => [ ⟨303048, 0x5803100d4043014405f014c05801a809a02ec0d003840f103cc104046012d05cc1ba07781d407301c906c419a065c1b5071c1ca07541d907f4220090025f09c42810a842cf0b882ed0c343250cac3190c583130c0c30e0c483190ca834d0d203140be42f30c043140d383860e4c39d0eac3a30e703ce10104000fd43f40fa43cb0ef83b00e703870df03620d0034a0d983630d643770e083850e3439c0eac3c40fd4425112445b1168458111045011a44a1137c4f213c04e313544d213544d913a0521151454b15ac5a517485c917605fa182861218d864918f86571a18678193864c196465119006621a0868419e468019d4658, 49528, 452, 280⟩,
    ⟨304799, 0x3009c00b0000000000004601d80b402600b202dc0d703d40f0030409c02cc0cf03a811d045015805f41a206cc1a506441c207a41dc07781a006701d4082022e088c237094c2840a9829c0a002950b303050c502f00b142e00c0431e0c9c2ee0c3430f0cfc3520cbc3250ccc33f0d9c37b0d243720e083920f0c3aa0e6c3b60efc3d20f9c3ce0efc3c60ec43b20e683630de83650e3c3a40e3839f0e5c3a50e943d00f243cd0f743d40fcc4061084431110045f11f84af13284d913644fc143452d14584e813804f714b055d15b057716185a016fc5be17185e0186062518bc60a175c61619106671a10667198c64c19e864e197064f19d468d1ab46c9, 49114, 448, 289⟩,
    ⟨305179, 0x2300e802200ac0680208087026409d027c08b01e406301a008102440c2040016306cc1e508602350944263098422d07a41ca0678153043410d051818c06dc1ad07001eb08f02880a3c2940ae031c0da03760d6c3290cc83570dbc35d0cd03320d083540cc82e80ad42ab0b202cc0b683080d103780e703b90f243e51058439112044811204250fe83be0db43220b982e20c043200cd43480da03940f083e8100842e118847612644d313544b81220483129c4d613b84bf12744c313ec4f4128846b119847d12744ad12e84ed15705a217045d8184065c1a306ac1a5c67f19c466818c45f8188063318a861a1874626189c63c19806891aa46ca, 48775, 450, 286⟩,
    ⟨285342, 0x24013c06d02480a903080e703dc0e303680d8037c0f103d010804e014c05fc1c407601f6087820e07d81f1072c1ae066816f05a416c052c12b04d8145055816c06341b007481ff08a4223091828d0a6429f0b442e80b903090c8c31c0c4831c0ce032a0c4030e0be02e10b842cd0acc2c40b382e20c343180ca03480d4c34f0d5c35a0d2832d0ce835e0d283340d6836a0d883830e903ba0f88418111047012684af12cc49c126049b1224461114c46511ac44f10d044c11644301070424104841610a0428109043f11a049112884d1147854b15f05ac16a85b317185bc16d05b9167858215cc555151856215b056815d05a216b85a016745a6, 48586, 451, 285⟩,
    ⟨291134, 0xc00f006602400bf03ec15406a01e5085022408b823a08f0213075419e05d0159054c14904c412104bc151058c17605f017705bc188061c1640560147053c17a06dc1f908a02770b243160d7839b0ec039f0e643970e3c37c0dcc3590d343540df03900e5c39b0ec43aa0e003590c4c2f20b3c298096c243086821208c02700a902ea0d243a30f9c41810c042d10b843f113043610dc425107c42d117047512704bc13184c412d44a9122444f10ac4060fc03e00f7c3d80f683fb10ac45111d449712cc4d813b4508142451814d455315c459216f05de186c646196067019a8667193c63d18185b7160c55414e450c138c4be, 48376, 455, 278⟩,
    ⟨277180, 0x13006c01c00ec051018408102ac0cd0410139059819306e81d807b0210087823809282660a0c27b0a382a90acc2a70ab82870960244089820007e820b081c21e0910251093024608ec21407c81dd071419f05fc163059017406541cd08142550a382d00c1c3320cf03540dc837f0e3039f0eac3ca0fdc41b113846e11b844d112c43f106440e10183ee0f7c3f20fe03f21018427112c46c121846f114043410704040fcc3da0ec43a90ea03b90f183dd0fac40010284161078420110845f11d449512c04c61390506143452614e4545156056215a857a163459d16dc5ca17605f2180c61618b063218ec64e, 48310, 460, 269⟩,
    ⟨282221, 0x4000000000000000000000000000000000000000000000000000f0084034011806402240ac03200e7042c12804f415505b017b06381aa07101d7080022408b0244098826d09e428509f427309a02520930246090024209042400900241090c24308ec23508bc2220840209082020c083422208ac236091c25d099c27e0a602a70af82d40bc03070ca033f0d6436f0e243970ec03c30f883fb105042e1110453119047411bc47111c4461112844510e042a1090425108041c107841b10384080ff03ec0f6c3cb0ef83b80ee03be0f403e6100c41c10a844911bc48712644af12f04c913b45011434529152855c15d059316b05bd17345e117a45e717c45fa17e060018145ff17f860a, 48311, 443, 304⟩,
    ⟨294859, 0x600240000000005007c029011004f01a409a032c10304dc17506bc1e30810216088c21f08541ff079c1d0072c1d107801fb086423909942880ac82cd0b802f50be82eb0b382a90a24269092822308041f007d01f607fc21208c82620a3c2bf0b782fa0c1c3100c0c2f00b842d50b502d80b9c2f70c3032c0d2036f0e1c3ae0f443f91084438116046c122849712a04a912a84a51260480118044c10e841d10243f80fc83f30fbc3ee0fb43eb0ffc41510b043d115046411c4472119c459112044210e043410e045712084bc13e853315cc5ac1780603188863118f063a18ac61c1838612183c6191884630190065b19c867e19f0684, 48027, 455, 281⟩,
    ⟨295514, 0x800b0000000000000b011808402f40e1033c0cf03140ba02b00c9037c10604f812a047811f0498130052c172068c1df08a825a09ac25e093c227086c20d0834223099c29a0ae02bd0a5026a08741ee07541db082c2640ab02ff0ccc3390c0c2c509b822708582310a382f90d703810d8c2f409c021b07f823f0aac33c0f2042d11044330fe03c50e7437c0dc838a0ed03ed111447c125047211003fd0f943b50f6443412544f814684f612b44580f9839a0dc83740e643e91090450119845d111043610fc45511fc4ca145c53b154055014d050f143051814c455915bc56c15d457315d8578162c5ba179c60e189063a18b865819b8653196c64518c4649, 47588, 450, 292⟩,
    ⟨303200, 0x1005000c00bc04b00d405301ac081022c09e02740a302980aa03380b803100e003fc129052c16f06281bf07781fe07f020f090023008d423c08f424c099826c09c0263090c257095024a092023f091c25e098826809c026f0a3c2a10af82d80bc030c0ca032c0c903390c443050c1c2f40b5c2ba0b582e60bb82dc0c1c3250c9435a0e083a90eb03d81014410102841910c441d10d8434110845f11f449c128049312404a91234485118443810a840e0fc43dc0f203a30eb83bb0f983f7104046112484c013c452f14c85551580558159455c15f0580163c58c164057615d059d161458a16045a416b45b717785f3181c63219d06771ac86d01b546ee1bb06f7, 47283, 450, 293⟩,
    ⟨300249, 0x78040017c07f027c0bd03640f203f4102042810a04080f103b00f804081050438128052c17f06781bb07201d407941dc07281b8073c1ed0820229090825c098826909b82790a242a40b142d40b302b90ae82af0a8428609c026f09e428f0a7c2aa0acc2c30b402de0b8c2e00bc03010c4c3220cd433d0d203520d543710e203a40edc3d60fc4402106c41910544050ff840a102040910304181090431109841d1068414108042f110443c111c456113844010d443a112c45d11b448a12984bd13644f513d84e513984e413b8501149053d154457115e056a157456215a457f16785b717485ef180860e188463f197066c19b865d18f862c1868603, 46925, 453, 288⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨290105, 0x5000000000000000000000000000000000000000000009005601a008903280fe0458135057418206641b406f41bf07741f307c41fc088822f08c0228087820e07e81e507381c006f01a5063c180060818405d417e06a41cc07b421908c0248099827a0a1428f0ad02e30bdc3180d183560db038c0e303910e7c3a90ea839f0e383870d9c33b0ca83080bd42f60bb82eb0bec30a0c4430a0c2c3310cec3400db83900ed83e60ff440f10dc45b11c848012804d213984e813c84f213a84e013204b512c04b0129c48c11e4473116443410b042e107842010ec44e118048112804a513044ef142c524152c57a16585ab170c5d7177c5ef180c6091814603184c61f188c630194065d, 46711, 447, 302⟩,
    ⟨295858, 0x1d00ac035011006102180740210097028409d02a40da03e011004c818306ac1b907501fc086020107e81df07ac1d107341df07801f207b01fa07fc20407cc1f2085c21a08541fa07e81e2075c1b807041e807ac22209782a40b002ef0c603350d203530e0837f0d7c3560dcc37a0d5433f0ce43440be82fb0c9c3520d1c36f0e7c3870d9034b0dd836f0d6c36c0e4838a0da43770e003940e983dc106042410d446e130c4d2136c4d313744c2127849e12c84b912b04b412c84a6121847711dc47f1228485126c493125048912144951250496127c4d413a451014c856516285a1171c5dd17dc5f7188063e18fc6511940661190c629186060f18005f0, 46316, 454, 289⟩,
    ⟨295396, 0x14012008c035011c06001e809902e00d703b810c04a4141056016605c417605f017305901570524147051414c055816c06401b507501f30850233092c261099c25a09502520908229088420707c01ef07bc1f9083422709282780a702ce0bf43200d1435a0d7035f0d5433c0c8830f0bc82da0b242d10b542e00c0031b0d0836d0e483ad0f343db0fa43f90fc43e60f603c60efc3aa0e583940e603960e9c3c30f8040710c4461120849a12dc4ca13384d112ec4a3125047f11ac45c1138447112845511c048712604ba13644f1144052714c053a151c54f153054e1538542150853f14dc532150854f157c583168c5c617c861f18f865919c867e1a1c692, 46050, 453, 292⟩,
    ⟨287618, 0x2000002c02600d603000b202e40f2055017d057815e0598159052011103cc14c063816c04b4102040c17b066c169057018406281ab06a41a1078c21008241f80794203095025408d4260092c2670a702810a182960a642aa0ad029c0aa42930a5c2c20af02ad0a802a80b442f60b742c60b802ec0cdc3360c2c3460e003900e6c3790dc03c60f903be0eb43ab0f5c4200fbc39f0f043c90f743e30e483930f583f40fe83ec0f3c40f10d443110fc449118048c1238481128c4c113344c612844ad12704ae13904e113504de13404cd14805281434507147850f14504de133450a14e451c14684ed137c537167059116b45cb17a460f192464619b0684, 45714, 455, 289⟩,
    ⟨287543, 0x4000003c025010806502380c103b811e050c15f05a0169058c151050813604dc13a051015105801650598163055c144052015c05e019706c41c707241be06dc1c3078c20708c4243095c26e0a0c28d0a802a90aac29b0a4829b0ac02b90ad42ab0a6829c0a4428509e428d0a902c80b682ed0bd82f60be03110cd03590dd437a0e083900ebc3bc0f403cb0f483ca0f1c3cb0f603db0f783db0f443c40ee43b00ebc3bc0f103dc0f843f4100040e105c43c119848812704a612b84b713184da13a84ee13904cd12dc4b713404d813444ca13444e013984ee13e0501142850e142c4fa13ec505144451b1498540157858716ac5c8178860118ac643194c655, 45501, 454, 292⟩,
    ⟨289862, 0x13009c038015c07c02500bd03ac10604a4152057016b05f417305ac170059016005a0169058c17405b016505b017205b0176062017905f819406941b207801f8081822808fc248099827c0a082a90afc2c00b482cc0ad82b30ac42a30a842a00a702a10a9c2a00a482a10a902a50b202de0ba43100cc43390d6036d0dd038c0e903b50f1c3de0f7c3e30fc03e40f503d90f443c40f403c40eec3c80f003b70f043c30efc3d50fb03f5103c4371144465123c49a12a04c1132c4d713c44f413c450013d44e013304bd12ac4b313084ca134c4db13704d813ac4e313b4507144851614dc53f14f455815c857616845c817745fc189062118a063c1904634, 45290, 456, 289⟩,
    ⟨292195, 0x6005402400e805301cc09802ec0ec043c132054016805f418d06701a3069019e066818b063418d05d817705cc178059c167057c15f05bc17306301a206e81d107c421408d424d09942980a8c2bb0b302e60b702dc0ba82d40b502b50b0c2a80a902970a6028e0a1c28e0a342a60a942bf0b682fc0c383360d6036a0e283a20f243ce0f803f710044000ff040b0f9c3e50f703d10f043b70ebc3af0ea43a30eac3b00ed43c40f803f9104842c115c47a12344a713544db13b84fd146050b142050513ec4ec13444d812f04b312a44a812c04b112dc4b413444da13904f5141451d14d855715bc58816605b617145e5180061018a062d18e463318e8637, 45093, 456, 290⟩ ]
  | 151, 147 => [ ⟨304560, 0x50000000000400000000000000024016406f01cc084026c0a502bc0b802f00b803140d003700f504a413f05b418f06d81c6076c1dd07701d907241c506fc1da07a8202087424809a82890ab42c80b402e40ba02ed0b702eb0bbc2ef0be03170c543170ca032f0ce83480d7835b0d5835a0d603550d483530da03740e843a70efc3cb0f643e20fc83f00f183b80e883950df036f0d9835c0d783730e243960ebc3c80f143c90f383d20f303da0f843e40fac403107443c11ec4a7130c4d313544d613604e213704d713b44ff1460531155c57e16785b6173c5e317dc615186c622189063218cc63f196066f199c65a199867019d867219dc6741a2468c1a3c692, 49282, 446, 293⟩,
    ⟨307339, 0x9402f008c00a0040020015009b027808a028c0c103700d902e40a002bc0d303b40f403f811a05881b7078c1fb083822208b021707641a1067019e064c1a006dc1d2089028a0af82d60bb42fb0c603380c602d40b242d00af82c90b402d90cc038f0e8438d0e3c3860df037a0cc42ed0bf431a0c8433b0d583750f2c41f10e044210f8424105c3f80e883560d343450cec3420cbc3340ddc3bd0f7c3f10fe83fd107842d0fec3e00fe84141084424104442811cc4aa13204ee1440510148452413a04b512d44c613a050f14b854f16245cb17a05ff1870639194c66219306261810606189063e192465719ac6731a2c6a81a1067519b86831a686b2, 48883, 449, 288⟩,
    ⟨301975, 0x35017009202d00f703cc11d04140fd030009d01b0063017c08c038410305f41b3081824c09cc284094c23507d81b405bc16204f811c051415e06ac1e208c02600a542c20bc02e00be02e20b302aa0af02b50b582e10c1c3360cf03820de43820d9434c0ccc3020b702cf0ae42b40b7c30c0d4039e0f4040710b045d1168432102c3e60df83630c4c3030b7c2ea0be432d0dd03b9100042211b4470128c49211dc4601114425109842310cc44e119c49712dc4ee14804f513f84de130849d11f846b11dc489133c50b15885b117b8618191064d19246461850606174c5d317145eb17785fd1818619187c62d190c64b19886861a4069d, 48524, 453, 281⟩,
    ⟨288749, 0x5c020013c097032c0c3044c15a04c412804dc0f203580f6032c0a7041c14505341bd08001f808d827408cc1f507981ac056c15705180ee047c15605ac19d07481d707b4247098026309b027108fc2600a802970b4031c0c9832b0ce03250c6432e0d383290bcc2e00aa82a80be82f80b8c2f90bd02d00c303690ddc39d0eec3950d183750e743590db03540bc42f50cf43480de43de105042611a049c11c84aa13a44a9121c47110c841e119c45210cc43e10ec44e11844941208470124046e10ec440107c403113448612e450f154856b16545d517405bf17105ad161858615a453d15905ad16b85ad16b85cc16fc5ab17005bb16b05e6, 48323, 452, 284⟩,
    ⟨293397, 0x6804a01c408c02e0101055019406dc1d107ec22508e021f07fc1f207a01cb0678177056814704cc118041011104b413d051015205bc18c066c1a606b41bd07401e207dc21c09302810aa42d60c3c34c0dd838f0e6438d0df036b0dcc3950f0c3dd0f4c3bb0ea039e0e2c3650cdc3100bbc2d20ab828a09ec26a093c236094029d0c0c35b0e443b60fa041b10d842b106441910a043310d8449118447511dc47011ac47a1240497121847711c046711584491114449113044b1118449115c46d11e448512784ba13304ea144853f15a458716ac5d7183062f18d063c1950666197863e188460517785b4161c55814e851f14184fd, 48182, 455, 279⟩,
    ⟨280317, 0x1800a004001800d4044014806402700de042012f04f815905d417d057816005cc17405fc18a06501ac07dc226091424a08e823e092c242085020b088c24b098825c08e422a098027409dc2840a402b50b3c2b008cc1cb075c21908e823008542280988275096c24f0a4c2df0c102ee0c003450d4434c0d2c3550da83ab0f043a10dd83690eb8408110c45110cc435115c46210743ce0f3c3ef10a443810703fc104444010f043310c0458117845010683ce0ed83b70f183d00f7c3df101442a10a8442115046c11f44a412944a613344e7141c521152855c16305ba170c5d0175c5e317805ec17545be17105c216e85ba17245d3, 47965, 455, 280⟩,
    ⟨280324, 0x60000000000000000000000000000000000000000000000000008403800f406b022c0b103380f3045812b058018306581ba07041d6078c1db07901f3086822708fc25f09e02890a0428309ec26f09b825a097424a093025108c8229086821408601fd07f01f8080420c07781e607dc1fe086c22909082650a1029d0a9c2b70b402df0c183190ca03410d7c37f0de83960eec3e5106442d110445b115846a11684621160443116044210f4424103c425106c418107c41610cc41f10584090fbc3e80f603d50f543d50f943f210003fb1010411104c42610dc45311bc48912944bf1390506147053d1560577166459b168c5ae16e05c417145d0177c5e717e45ff17fc5ff17fc615, 48053, 445, 301⟩,
    ⟨290051, 0x1801c00cc03400d003d0140066022c09a02b00d703c0103041c10d0468140059818406b01c607a4204086022608c423809342560960261095026509e427209b826109382510960243090c250095425e097025d095026209ac2570944254094025d09f827e0a2c2990a642ab0ad42ba0b202e90c3032d0cf435c0df03940efc3c00edc3d30f843ed104441e10b0452114c456117445b1178463119c45e116c453114044a1138437104c40d0fe43ed0f943e20f903f81018408102441310c043c1120455117047912704b713544fd141051b14bc52f151854f158457f16685b017085d417885fe184c615186061f189063218dc63518d8632, 47791, 454, 284⟩,
    ⟨296823, 0x400d00a400d0014038011005001b805d012808502a809a02c40e703f40fa048413e055c18c06d01a3063c1ad07081cc07b021c090c2650a202910a8428e099426109b8267091423a08dc232091423f085021d09942940a502be0bd02e40b002b60a742970a5029209e82830aec2c90b442de0b9c2dd0b943100d083670dd83550dd03b60eb439a0ec03b40f4041010fc43c11784861184446115c474119045911cc47311ec49511f445610f441a10003f60fe43f40f883d70f183eb101c3fd100843c12404ac1350501140450e149851213e051014e053214f8573166459316745b6171c5d317a05e817dc63618cc61818ec662198466919b06521a006b3, 47380, 451, 291⟩,
    ⟨301641, 0x3000401701380660110052019406f013807601dc08102800a4024c08e03340cc03e013f05a816406041cf0844222081c20c0854237092c266096027009c823b087424509e42520974250084820f095026108e022409042790b182ef0b0429c0b582be0b602d90b242ec0b803060bc03010b482bf0c003080c303190ba82bf0cec3970eb43980e743900e4440310303c0104c42712104a5128847f112c47111ec48a12384871158474125449e11a442e108040b10383ef0fa83e40f503e4104441810d446a126c4a713344f1142453a159855614e855215dc586164859816605a9168459015f859216e05ba17385d117f462318d46431a1068f1a486bc1bec707, 47001, 450, 294⟩,
    ⟨298191, 0x1a0130065016005201400ac03a40fd04140ea030c10404d013504880f5037c0fb04dc124042811104a41660668197062c19a07281dd07481f0084421d091c21f080c228097029d0ac828e09b427b0a442d50bf82ec0aa02780a202940a442a90a0826609c0261097c29a0adc2d80bc42e80b903000d2c3620d403410d443530dc038c0e7039c0e903ad0f6840c105841f10a441110744270ff0408108c40d0fd43d80eb43e410cc4661134421106c435119c4ae1238465119044010f844f11904751204486125849512c04e5147453d14784fd14bc55b15f058115145131508575164059415d458116d85ff1828627188c609183062218a4636182c5fc17c45cf, 46694, 451, 293⟩,
    ⟨284905, 0x900250158079022809d02780ce03940f003740a6030c10b048c122041412605b81a106d817f07141fd08281fa06d81bf07241e8073819e0640196066c1d2082822c08fc21207941b507181e9082c259090823008fc27d0bb02d10af02930b303040be02df0acc2ef0c2832b0bb42da0c8035e0dec3580d403290d7036f0d283580cd831b0ca835f0d643350d683580e4c38f0e4c39c0eb840b0fb03c90e903dd108444c115443f11a8474118c45d11ec49412c049d121848b12704ca12e448b1158420110045711ec484119447e12744d5130c4b21370501148050f13884fb14ac54d153c54b15f459916c85bb16d85f61848611176c5bd173c5e2, 46397, 454, 288⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨294790, 0x110174095028c0d3044014005e017c054417b06a01a4066418d06b81ed07dc1e107d01f4081422207a81af06f01b906681a7068818e06a81f5081820c0910258096c27e09942380958273091c23e093c2630afc2ce0adc2d10c4034e0cf83450d383540de038b0d043400dfc36c0dfc3b00e0037a0edc3780cf83410cd432a0c583060c803320dcc37a0da43c11028405105c450113048f130448f12444a212944bc133c4c213184cc12cc4a412a849a11d846e1180447113c463115c467121848912a84e013a04ec13f852a153454314c853b155856915bc55b15b059e16c45a916685b317a060e18ac6581a006bb1bb86ef, 46062, 460, 278⟩,
    ⟨297892, 0x1c00e010807002740c203000cd03100ab02780b203300ed041c1260534178068c1bc07001b406b0194069819a066c1b8073c1c507601ee080c22a08ec242090c25c08ec22508201eb07481ce0780214090826509ec2850ab42c30bb030e0c803120c142e00b202ba0b082e90c6035a0dbc3910e5037a0d9c36a0da43790de43570d043240c643080ccc3850ef03f9106040f100c3f60f9c3ef0fe43f90fe43f60ff84011060446119c48712d44de13d04e9131449b123048e11c447711c446d11b847612004b413584e8140c50a141c4f513e84e113844db13a050314e456516505ac16e45c717185e317785ec17c0613188c6441960650198063b187c611, 45763, 454, 291⟩,
    ⟨291600, 0x801b015009e03a812f05bc19f070c1c706ac182056813404340fa03b00f503e4104045413905d019d070c1d407e820c08381f5076c1df07a820c086822f08e4255099c26d098024a08f823f092c251090823308f026f0ab02d60bd831f0d6c38b0e283580c642f00b682cd0a8828009f42ab0b703040cac3510e543da109443810c440d0fe03e60f303a40ddc3760e2c3b70f243c20ef03d5101441510684111088436111043c10cc441118849212f04d613944ec13944cf12bc48d118c452113846611d048d12a44d9146454d15fc5a116f05ba1698577150050d136c4bf12e04cb13a051614f456716885dc184864419f46ac1b4c6ed, 45530, 458, 284⟩,
    ⟨290164, 0xc803c01f409702a00ba036810804d415705a81a206401c105f412c04380e3037c0e3043812c05f41c107081dd07741eb07c81e1075019506401b506b418f06941a1072423209bc2810aec30e0c0c2e80b202900a282af0a7c268097028e0a7c2d80b6c2b40ae82d60bbc3020c542f10bc831b0c7030d0cc43740de03a60eb438c0e643ea0fb43990e5436a0dd83b90f3c3b30ebc3e40ff8446115c42f10203f00f483aa0e683bd0f3040410ac42311604bf13f85021468506146452814b84cf122c4751128452116c490128c4f114a052c150c53614d853c14bc515142c51814b052c142851d146c54815e85a1173c60518f8638194864a1948655, 45233, 457, 287⟩,
    ⟨290662, 0x1a00ac04601980a2035410504cc15005c4183063c17e06101860600180060817d05b416f059415c056c15d059c17c063418b065818d06841b706c81c8075c1e4084024b09782610a1c2b30b482e80bc02f10bec2fa0b8c2cd0ab829e0a3827b09c0264097c2660a5c2ad0a942cd0bbc3160cdc3520d7c3700e2039d0ed03b60f0c3b30f283e60fb83d90f904060fcc3f90fc43d80f283c00ec439c0e743980e803af0f0c3cc0f90416112447b12244b2137c4f31418513142c4fd13f04ee13684d113084b912fc4ba12b44ac12c04be13204c7134c4ed140050a1430510145452a150455115a058616bc5cf17d0600184c62718ec6411904643, 45062, 458, 286⟩,
    ⟨294001, 0x40006002401f015007002840b803080f1045413504f816205f818f06a01b707101c7072c1ca06c019605ec166058415b0588155058016a05b818806741b207542040868236092825109b82670a742a90b243050bc03150be82f20b7c2e40b542b90ac427909fc26109d42850a0c2bb0ae42e60bd031a0d003670e6838c0ec83920eb43c10f443ff0fe041b102440d0fc83ef0fb83de0fd43bc0ee038d0de43920e003a90ed43e00fdc429111c465126c4a313284c8134c4e313a850114244ff14304ff13e04f213744cf13244c612f04b412904a512484a012b44be13e051a150055915bc58416105a216fc5d117f8622186861018d4640190864c1908627, 44816, 456, 291⟩,
    ⟨297323, 0x74049015006601d007f026409c02800a7029c0bb03500ea03c410f051016105e019306ac1b607581d806e01a3064817f05ac15e0574176066c1b007501ec07dc201086c218084021d088c22b08e025909802710a2c2a40ad82c00b682e90bc42f80bdc2ea0b602c50ac42a00a5029a0ac42cb0bb83170cf83600e0438e0e383850df43800dd43730df03950ec03d10fa83fb102c413104c4020fb43df0f643cd0f083c80f303df0fcc40b10844381168480127449e13084db13584da131c4ab126c4ae12ac4b013044df13d8507145050b14204f513a44e113504cc133c4f414185201504555159858f16f85c217885fe1810607181460417f0609189463018c0625, 44477, 454, 296⟩ ]
  | 151, 148 => [ ⟨303809, 0xd00280000000000006c034014009c032c0c402b40c8039c0bc032c0ea040811d04300f7045c190069016c06681ae07141f308201f4084021708002130944256093c247092425c0a382bd0b102c40af42f10c9c33d0d303240bb83120d103340c603230bd42e40c803440de83cb0ec83640da43b60f6c3dc0f6c37b0dc037f0e243860e503990df838a0efc3cc0f403ba0e783810e383bb0efc3a50dd035b0dc43bc10043f70f143eb102c421110447b11e047c121046811fc4ce13744b913144e31334508155c54b157857715ec5a017445d6175060117e85da17d05fa1820638193c6631a1868c19e468a19e065d1a08686195464719dc678, 49069, 450, 286⟩,
    ⟨306779, 0x23013c06000c80350094005012805f02300ba02e00c202f40e002f00e003b8149058412d048c127051015205bc17d065c20b079420807ac1dc07a422c09bc242097c1e908d42520a0828909982a50a7c3250c083210c502e90ce83200d5032c0cb82f30c643100c8032c0d903270d783600e183cc0f1c3c80e503af0e803c40f8438e0e3033e0e443bc0f403ba0e783a00f044000f503aa0df03850e043cf0ea43ae0e983a50ff440f116c44b11d0465111848711244b312144b512804c513084f314184e9144c52615a85a8169456f158859e16d45ec17b45f5179460b185460c18345fd196c66d1a846a5193466f19cc6a319f4666192c64f1ad46a1, 48630, 449, 289⟩,
    ⟨299737, 0x1e02380b6030016b061c151057815102f807b02cc05e017c09b02b80cf034011503a413a05e4183066419a0680180073c1ef07841fe08781f907901e206881ac07981c806f021208dc2260a8c2c90a942ed0c542d80b043170b6c2df0c302ce0ae82fd0d343230d643360bd832d0d5c31b0bbc2e50b4c2f60d683700df83d9103c409118045c10743d70f283580bf03230bf82ec0c743660e043cb10bc415101843210b8413102c4110f4041711ec47811bc4b512604b712bc4811090454110c44613244d513b0549169055b15d858815385601630549147c56315c458817345f117705a9173c58e145850b154053715505eb18146291a746a61a3c691, 48257, 449, 290⟩,
    ⟨282226, 0x1500c402b012405801a808202380e403c8112047c117059418006c01af06541a606a81c9066c182065817e0628179066419905d8187064c1bb06f01a7069018406341d207c01e206f81ef081825d09e82910af02a20b382c10bdc3000b342ec0b182ed0b782ec0bd02dc0be02e50c743170c143000b982e40ba82d40bcc2f00b782e30b9433c0d383830ed03a60e943bc101841710043f30fec42c10e444f115c471118848012784ab122045411e843c1148445110c4430fb4406104841010d441b1148438111047711a049a126c4b213704e414b0523154857315b45a916785bf17285ac170459f16b058f160859d15fc55f151054515b056e, 48064, 452, 285⟩,
    ⟨289380, 0x27014405b018007502740ce03e411d04e818106901d007a01f007381ea08101fb074c185046c10e04f816a0538141044411c05b41ae07001c006d01ad073020c083021d088023808682600a2029a0a702b50b002ee0d243430d1832a0d2c3540dfc3770d703400d583510e943aa0da831c0b0c2800b342d70aa429a09a82780ac831a0d6437c0e4038e0ee03e3106840f108442e112c4401040405100443011204651158458117446811c447a11c847a114845b10f4443115847a11c446b1194438117c46e11f446e12984b113044f5146855016285b816e85e018345f9187462918dc60e17c85a616705bb167857d15b456f152854f, 47916, 454, 282⟩,
    ⟨281883, 0x180080068052015c07102840a403880cf040c117049c137051016b05c819f066c1a107001af06801a006d01f2086c21f0960257094425d09d0223086022507cc21c095027f0a642bd0b542b60a882a409ac26a087c1ee075421007fc20709d82910a702c30a382a30a2828b0a482c30bdc3510e903cc0f243f00eb438a0de436b0e1038b0f143dd0fe0433114045411c4449103c3cb0f6c3c30f103df101043410dc48e128c460121c4570ff83cc0fe83dd0f844091020417107441510d043110e443f112846911bc49612e44dd141850f14c855515c8592164c5b316dc5ba17145c117985e617a05f017805d017245d216f45d5, 47650, 456, 279⟩,
    ⟨280467, 0x140160098032011c053019007d02740bf037410404a015b06441b407441d6078c1e607b820a087423f094826009f82900a9429d0a3427e09b0268095025008dc21a086020f084c212085820d080020908001ff07f41ed078c1d607781e70800220090026f0a502c30b982fe0c583260ccc3400d683710e0c3ad0f403f810584311100448116045d117444f111843c10dc443110444011004401114446115444110b441a10183ff0fbc3ea0f603c60f003c80fa03f9102c417104041c107442c110044f119c47512644bd1384504144452d151055a15c0576162058e16685a916d45d317845f2180860c1860618188861c, 47729, 458, 276⟩,
    ⟨287813, 0x150120077024c0a202fc0dc03c4103044012604f816205d018806b41cd07e022a0908252098027009f0278098c24f0950266099426b0988254096826409942660988253091823508c823908c8222085421708cc25209b826d098c25409a428a0a6c2900a442940ae42f30c6c32e0d343630e303b90f703ec0fac3e70f983fd105c42d10f444f113c462120849a126047f119445e118c4631120421101440010004070fe83f50fc83f40fe43f30fcc3ec0f943ee0fd8400108043f1168474123c4a6132c4f41420514149453014ec541154457216a45c6175c5f817f85fe1864623187c616187062918e863b1880610, 47593, 460, 273⟩,
    ⟨297432, 0x2100cc049015006801d008b02940bd03340dc03a80f5046014a05d017e061418106841bc07641ea07fc217089c23108c425009e828509c4264099427409e0266096426009a425608e822f09542830a6c2930a5c29e0aa82a90a7c29b0a782a10a5428d0a6c2bc0b6c2ea0ba02f60bfc31a0cc834d0d783770e383950e4439d0ee43e6100440b102041a1100455116044e114846111944501130462120c48211bc44510f0433109440c101c40d10484030fc03fd10a4455118045f117048212744c113204db13984f313cc4eb13ec529157c57515e857616585b917685e817b45fb185462a18d0634193c67019cc666191c643195c679, 47156, 456, 282⟩,
    ⟨300162, 0x200000000030017009c043018407f02700af03200e1041412c0500158059815e0588165058c16b05c817305cc168059816b05e019d06f01e7082c227091426309fc2a50ae42bd0ab828909b4255093025209782710a342a20af42d10b2c2c10ad82b30ae42bc0abc2990a242810a2c29d0b002f00c7c34b0ddc3980ea83b80ee83b80ee83c40f543e40fb83e70f543cf0f3c3cf0f5c3df0fac3fd101c41310804211094431110445f11a8466118c452112043f10c843a113046c12284a913184dc13944ed13b04dc13404bf12bc4a712804a612d84d413b0501148054c15f05b717986081888639192465b19a066d19b466b194863f18b861f185460c17f45fc, 46740, 451, 293⟩,
    ⟨297794, 0x1b0100059018406c02140a402d00a603700f403b00fe049c134049c11b043811c0490121045812c04d813604fc15e060819807041fe07a81fa083c210082821808782200970267098827c0ac02b00b442e10b7c2e00b602c50a1427809902610938253097c2620a382a00a6c2ac0bb02ea0bf03090c443110cb83360cbc3640df43a80e9c3ca0f2c3e70fd03f40fd83f1105040d10003f30ff43f610143fd100840510404120ff840c105043c10fc456119446e120848211d845e11d846d11b0460118845d11b0487126c4bc13a05081450526151c53714b8542150c53d155c56c158058b166459a171c5f817d860818b460f181061418085ed17cc5f017d8602, 46474, 451, 294⟩,
    ⟨292946, 0x6402280a602b408e02d40de02a405f035811203780ec03ac12f0454103036c1140430174065013803b8129059419605f41e107cc18904c0200098021507781f208e422807dc2620a98282083825f0aec2d8096c20d0a0c2eb09e82720bd02a508f021f0aa43340c0c27d0a702d60a6c2b30ca43480c342d90c243570d2c3710e8c3500df43bb0fc43b60dd83980f003ec0ed042710903a80e083b911a847310303d7104c4070e9c43011c44790f943c810dc4a911103e212604bb118444812704da1144416127451513644c713844e113844f3151c587159c4f7146051215e458015ec5231574550164c58e16cc593175859616e45b9174c5ba17185a519886bd, 46085, 452, 293⟩,
    ⟨285523, 0x4000000000000000000001005c02c012c07002440be03a811404b81420594175064419506801b007081dc079c201081c218086020807e01f1078c1c706a019005fc1710604193069c1b006841a106a41c007241dc082422d09642750a942ba0b3c2f00c303400d243450cdc3380d643770e4838a0dd835d0d5c3640da03590cdc3070bbc2f20c143060c183000c0030a0c6432b0d2035a0d5c3640df83bd0f8c402106c435115c47812a44b012c04b112cc4c2130c4ce13384d313684be12c04981224469115844911184491114443110c44d117447211e048412284a412f04d213e051c152456f16545b617345eb17e8608182c60317e45ef17c45f117d05f0, 46115, 452, 294⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨295815, 0x2e00e80280190072021409502900af030c0c903680e003600f1040813504c8133054c1710628180061c18c06481a607301df07601e307cc1f6088021a085420c07dc1ff081821408081f0081822408a022f091823f094c26c09e82930a902b80ad82df0b842ff0c5832f0c5c3300d4c34d0cdc3400d303420d043390d0834b0d2834b0d7c3660da836f0e4038b0e2c38a0ebc3b30ecc3c60f8c3ed0f90406106842d10b843a110c44e116845611b047211a448f12b44b212a04a612984a3127c4ad126848b120c48212904ba12d04ac13044dd13a050014444fb142052b155c56215c457715f059d16405ae17205c4176c5ea17c060117f0614191063318b862f, 45493, 453, 294⟩,
    ⟨298267, 0x10030019007a020809302fc0eb03c80f803b810b049413104d412504d4146056014804f816205f418306281a407401d707581d807d822208cc23b08ec22d08c0243093c2390834207085021e086821608e4255094c25b09ec2ad0b042c50b482e30c283330d143460ce833e0d3c3550d283260c843280cb03320cd034d0d6c3630d943670e483a60eb03a20e643c10f843f50f983da0fac3ee0ff0409101c408104442e111044f1198483125048d11fc499130c4c3129048e12844b312b04991214483120c48a127c4a412a84bc13a450b14485371564568156455215d85a816dc5a415d057f1610594165458516585b817a060418986621a746ae1a40684, 45239, 455, 291⟩,
    ⟨287118, 0x44029016c0a303800fd042c13004e011e03d80dc038c0f7048014605e01bb073c1be06a819905e813504000e703f813705b01a607601f107a81d207801f4080820207d81fd085823609242660a742ba0b342e50bb02e10af0294098425909b826f09e82a00b502f70c1832d0c942fb0ae028a0a282ab0bec3460e603d60fa83dd0f5c3c60ebc3950e903b40ed439b0e503a30f543e70fdc3f00fdc3e50f303c20edc3b10e903b10f2c413119449912b04d113984e212ec49c11b8448113c4731308518153453c144450513d84cb12c049b123448312644c613d852b14b851e14ec56415dc56b156854f153856215b859117005d617a4618198c68a, 44948, 457, 288⟩,
    ⟨292274, 0x2001700ac041015406f021c0a202f80dc040812a053c16b06301ac07081ce07481cc06f81af065017705901510520148055c154056816405b017d06641b207141e0082421a090425d09e02a30b082d60b3c2d60b382d50b142db0b542d90b5c2b50ab428a0a4827209f42960a782b30afc2b90bc42ed0c403420d443850eb03b40f643de0f8c3ec0ffc418106441310183e50f4c3c10ea43b50e503b00e7039f0ecc3a80ee03c20f9c40d10fc45c11ec48c12b84ca13904f5140850c142c50813f84e813904de135c4e013844d813084bb12d44ae129c4a012904b513284e013f8527152456e16485b417285db179c5f918346191870620189c62d18b062d, 44811, 456, 291⟩,
    ⟨296713, 0x10000000003802200ec040014c072021809e03480f7043c12c04fc1360460120057c19f07041b607301e907a01c406681890618184060816a05b018b06901a406441a607481f407d81f5088426b0a4c2ad0ad02c60b482dd0b602b20a882b30b482d00afc2c60bb42f80b502a60ab02ba0ae02aa0ab02c40bb83230cf83460d383790e983ac0e6c3b40fb841310344091070426103c3e80f083a80e983b20eac3a10ea03dc102040a0fc43f1109443810c4431116448912a84c1133c4de13e850413dc4e213584f4142450013744df14004fd13404aa124849c12884ae12fc4dc146c54b15b056c15d45a417145be169c5b817dc615187c628188863219746701944638, 44477, 453, 298⟩,
    ⟨297154, 0x6006c04201a808f02b40b0029c0a402900aa02c80c203540eb041c125051816005fc1a506ec1cc07241c706b819605f4166056015b058017f06781c6076c1e607dc21008cc2370934249090c23108b424409702750a042a40b142d40b7c2f10bf02e50b482cf0b582bd0a8829e0a9c2a00a642c10be032a0d4c38b0ef03bd0e4037b0dec3650cfc3420df83bb0f783f7107841f104c3fe10384130fe83ed0fa83e20ef83ad0ed03ce0fb440910f44691200488129c4c013244c012d04b212884a512984ba12e04c113344e9140451a14a452314544fe13884d713584d313844f1143852a151855915e05a017145e317d85f717dc5f417d85f017dc60018506301910647, 44143, 454, 297⟩,
    ⟨298444, 0x5c04701f8082022809702d00dc034c0bb03080d503dc0f703800f90448145050814005b419c071c1ae05ec174067c1d507041800590184075420207a81d2079c220093023808c0223090424f08b422808cc26f0a4027f09ec2830b243010be82e00ad02c90b942f00b982c20b002d10bb03190c8833c0d1c34d0da03730e283830de83770db03730e0038c0eb83bf0f0c3be0f3840310944240ff83c90f8c40a108c40b0f503e710304541198452119848112bc4ad123049212804c2128c47011b049813904ee13044ac1340520152052413dc4de1428528146450613f851c1500548155056316585b4168c59916a45da17f85f617685de17e861c186062818e466e, 43884, 455, 296⟩ ]
  | 151, 149 => [ ⟨308303, 0x18009001000c00000000000000000001c00b40540184075029c0ca03440ea03a80f504340f7044811b043812004e414c05d41a306901ce07801ed08682360914234089022a08a022808d423008b024a0a042a00b042ef0c5032e0cf83460d1832a0ccc3420cb03120c283050c803480d1432c0ce83740e303a90ed43c50ecc3cc0fc43d20ed439b0e443820dfc3870e3438c0ea43c50f303d00f743d80f003b90e8c3800e143a10ec03c70f78412107c45b11f847b117046e126448c126448e123c4a912f04ce13dc4fb143451a149056216385aa17045d217105e617d860a186c5ff1808602188463e19ec6841a7869b1a6c6b31b206ce1aa8687199066319cc670, 48415, 446, 296⟩,
    ⟨300632, 0x801c00a7049814e052812704b40c3027808401f009f02a40ad03680d2037c0ff04fc14404b413206081b606d41b6077c21a089424d085c1dc07901f607bc1b605f81cf0870216085824709702970a6c2d80afc2d40ca436e0d4c3260cb03570d242f10b7c2bb0b142e60b942dd0b6831b0e103720d4c3610e4839e0eb83a00f443c410044310fdc3a50e4c3a00e043190bbc3230d4c3700e343b10fa040c114045d101c41410f845e113044711984b012c44bd127044f1140459110440b0fc846e136c508147c56d16305b916d05ab15cc53e1568572158852d15945ad179860b184c5d816ec56d157855e154454717fc6421940642196c6951aa0699, 48001, 450, 289⟩,
    ⟨282133, 0x1100ac04601a407d01f407d020409f035410604b413a050c14e05a419206b41b606981900600187065c1a2062c17705f419106b41ac06d01ac066819b06881c007181bd06c81b70770204089024509842740a442a90b0c2d50b502ce0b302d70b742e00b402c10b382dd0be83030c182fe0bb42f10be030f0c282fa0bac2e90bec3070c883350d1835e0de03960f043ca0f543dd0fb0409106c42b109442d10d844811ac47b122848811d046c11c847811b844310b441910644241088425108441a10bc4561210492121447712084a513304f714205121458531158058c16c45bc16ec59b163c5931654592161457a15d857a15e057d1598557, 47815, 452, 286⟩,
    ⟨291451, 0x1200b805e02180b4035410404d415805b417605e017405d416d0578151057c18e06ac1ae06ac1b307001d1074c1c406b418f05cc15b051813f053c16605c417006041a5076820a08e426109cc2730a1c2c10bcc30d0c843390d283660dcc3740e283a60e6c3580cd833f0ce431d0bec2dc0b6c2ee0bf03030c1c3050c483220ccc3410cdc3210c303040c5c3380d6837f0ea83d70fcc419114849812d04b1127848d1238493123446c118045d114443410b443d1120451112843f1114453116045b118c470120049612f04e3142c52c1524568161058c163c599165c593165c5a016c85cf176c5e2176c5d7172c5cd16f459615c055d1568556, 47701, 453, 285⟩,
    ⟨282727, 0x10004c048015407b023408d02700a902a00a402f80f704e015305c819f069819505f015b0538151057016b06241a7070c1fe07c41e807341b8067c1ca083021c092024d09d0251098026a098c25808c022609082b50bf02e50b202be0ab027609ac29d0ac42ad0a002660a582ec0c142fb0be83340d1434b0d503160bc02e50c883630e4837a0cfc3580f1441010ac40e0f483ab0e983c20fd44331168449108c42410f842b1058432106440d106042e112846711ac429105041e1094414104c432110444a116846111e847b124849312cc4c41384507145c5321530571161c5a916c05bc172c5c417445a4167457f160058b165059c16f45de, 47389, 453, 286⟩,
    ⟨281636, 0x80040032012405d01c807f02540a802bc0cd0394115052816d06481a506d01d107b81e807b420a0878245098c2780a882960a3428d0a08260096824408dc22d08bc21f08fc24008d8232084022c08e0234088022908981e207041cc07c81e5080822f09582740a682cc0c4432d0cf83350d1837d0ec438e0ea03e30f443eb100042810c443110b843a10e444910f843610e444c10c842b112c45111c4447117c45b10f040b100c3e50f683cd0f603e10f8c3e90fd8408106442710ac43410f8448115c46211fc4a012e84d313b0503148c544155056615b8577163c5a516c05be17345dd17d4608184c621183860a1824601, 47389, 458, 277⟩,
    ⟨285559, 0x500000000000000000000000000000000000000000000000000000000002801a0068027010005601b409002900ae03500f604401300504158062c1b206f41c507441f9089823e08e4238096c2730978252098c26b09cc264096026709dc263092023e08e023c08b822708b023208bc228089822c087c210089423f092425a097426f0a602a00a5429b0b1c2f40c043140ccc35f0e203970e583b20f3c3df0fdc408108c439110c44b116c4681180458118446e1190453115444f1130442106c41710a441e0ff43ed0fb83fc0fe43e70fa83f610104020fc040410704311100445117448312884b7137c4ee13e050f14c454c155056916285af16f05bd16f45ca17b85fb17e85fe180c61818c06231860627, 47339, 440, 314⟩,
    ⟨297004, 0x5c02100400140080018000000000000000050029016c08102d00db042812d053c160058417305a8161057016405a417f06ac1da086c24209dc29a0a9c2ad0aa029d09ec272096c24a08e823508d423008ec25909a426209e828c09e82760a0427d0a1c2a50ad82af0abc2c60af429d0a3829f0a3c28b0ae02cc0b983170d2835e0e383c90fc83e70f943fa0f803cb0f043bc0ee43e21048423115448c12c44ae12fc4c212d049911ec46410c441c10183f10fa03fa10143ff1038421107c41f1094433110845711f849812984b513184d813884eb13c44f613e451414b4533155058016a85c9181062518d063f191c64618e063a18ec645191864f194864e199c66f, 46957, 450, 295⟩,
    ⟨294168, 0x14002001c002800000d8084025c08802ac0b602ac0d803ec11b03800db03ec113052414f053811d05f81cf06c41cf07f41d5059c1cc08e820406f81e408a823d0874229096026209182720aac23b095427e09f827a0a4827b09a82ba09dc24d09ac25f095426f0a6426109c02b00b102cb0aa829b0b3c3490cc830f0d303570cfc39c10443d60f4c3d70fc03da0f283900ff4424100841e10d04120f4840e10b4411104441a10fc47e120843511384b0122c46411b8467114c442115445510b440511684ac1238453120847d118c49013984c912984f514e052a13a851f16045a715d455216105bb17805d417785d517e45f618d867018c45d0176064418b45e9, 46484, 451, 294⟩,
    ⟨299791, 0x4c028014c08e03280de03d40fb045012104a41320494114040c116047c126049812204c015206001a007101c7072c1e107a0218089c222085420c088023f095827a0a3c28b0a982c20b942ff0be82e00b042a30a6428209dc25d0914242093c26e0a3829d0ab42bf0b9030e0cb03390cd43270c7c3410d583820e3c3900e5c3ac0f403f9105c41e1080412107842810884220fec3e70f803e40fe03f51010400103442c1158475121c47a11d8480120848f1200460112042e10ec45c11dc495127c4a112f44e6140051c14a852b147c51b14a054214f4548154056816505b617685ea181c61218c864c199c67319b865318f462b18185e6176c5d3, 46248, 455, 287⟩,
    ⟨301323, 0xe01bc0a104400de033409002240d9042012103e00e703100d403940e8049c123049413404d4135057017f05e817e0568170063c1b607701f208042150898229098028c0ac82a70acc2b40ac82be0a742d00ae82c60ad429d0aa427e0a9429c0aa029d0a282a809fc29a0a482a60af02a30af82d70bf830e0ca834f0dc03910ec43c00fa03e90fac3ff0f803ee0fa04041020405109441410bc40b10bc4491144446106c425103041a104441f10b042010ec4311158448117047111e048911c448711d448012404ad136c4d0134c4ed14a055115a857815dc55016245ae16f85e416f05ae15f058916685b117585f1181c5da16c05ba16d062e189c662198c636, 45871, 452, 294⟩,
    ⟨285255, 0x60034034016c07d028c0de045c12104a8155060019a06c01a906841af06f41d307b821b090021307b41da07801d707e41ae052c14c05b819c066017f05ec18a06f01bb0688195073021308fc26509082820a542f30c183170c3c3140d443590d3c3460d5c3820e703750cf43530e2036e0d302d90c283110c803050b582e90c703470cd031a0c6c3390d8437a0d9835e0e143cd0fc8425100c42712044b513144c212544a6130c4ca12ac4ad12dc4d513544cf12cc47d12d84a9122c44b113444e117446c1184455116c46411a046e12584bd13404e2143c53e15a058e16705aa16f85d317805ec17a85e917b45f318146161874621, 45786, 459, 281⟩,
    ⟨292793, 0x7006403e019408602a40c803bc11c053016705e418e06541aa07441f507c01ef07fc209082c20107e41e907381c407001af069c1a306941b006e01ca07601d1074c1f1082420e085c22a092425f09c027e0a4c2b20b5c2f20bfc3120c7831a0cd83580d8836a0da836e0dc837e0e3838c0de83710dac3550cf833c0cf032f0c943160c5c31e0c803410d843720df03900eb03dd1038432112845d11e849712ac4c513884ec13944e1133c4c013344c712c04a8128849311d046111bc46c117c45d118846b11d048d12b04be134c4e113d04ff143c5291524562159c57316245aa17105db17ac5f5181061618bc647195c65e19ac67d, 45615, 459, 282⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨300418, 0x2c030007c0600138075025c09c02e80c003080d303b80e6041c10c04a813504d815804e415a055416a05ec18006781a907541e8080c20f086c224090c22708d423208b423108d022108b022508a421f0844227085823008dc24309c426e0acc2c40bc02fb0c803370d143530d443550d4036e0d1035a0d4034d0d783450d5434a0d383530d2c35d0d7436d0e2c38e0e8c3c20f103e10fa03f80fa03f90ff0413102c425108444b1170461122c47712804a012784a812804b812784b2129c4a912744af126c496124c481127048e129c4a513044dd13f052414d854e161857d166c5a716905bc16c85ae169459c16a45a816cc5cd17b460418d863419c866a1a2c690, 44970, 453, 296⟩,
    ⟨284182, 0xac051022c0cf03c0102048415105d018c063018a0604182064819205ec15d04740ff044811c048811d049412d04e415905fc19d06dc1c7078c20b093026e09d4266098c262099026909e827c0a1829f0abc2c90af42ba0a442830a1829a0a942aa0ad42ad0ab02ab0a982a00a582960ac02d60c703500dfc3960ed03ce0f803fa101040b103440d102c40b0fe43d50e9c37f0d8836a0db43780dec38a0e5c3b20f343ef103041e10f446212944c913844d612e84b312e04c313404c812f04be137c4ee13d04eb13204ba12744af13504e113d84f2137c4e113b44f613d44f013c051114d856a16745af17085d3178c5ff1870622188861e, 44666, 460, 283⟩,
    ⟨292270, 0x4002c01800b0044015006f02280a4030c0e403f411904f015005c418e065c1aa06d81ad06981ab067018d060c1680590163054c14b058c16b059c17a065c1b207101d307cc21a08ec25209e829f0aa82b60b382d10b142d30b5c2c90b202c90b182c00ab829e0a9029b0a142930a902a20aa42c00b582f20c503290d303740e2c39f0ef83d80f843f31004405103840e10083f50f8c3c40ef03b90e7839d0ec03ac0e943b90f3c3d90f9c3f8106c441115046b125c4b612ec4d613bc4f813f850b14184f913e44f513b04e613584d013484c312c04b612dc4a412b04bb13444ee141851b150856a15e058e16d85c9174c5e417e4605185461d187462b18cc629, 44556, 455, 294⟩,
    ⟨296286, 0x5402d012c06d02540a302cc0ca03240cb03300d203600e303d010b049c145058817606501a706d41c006fc1bf06f01b0069019f0638189062018406441a506e41d607e021208dc250099827d0a0c28a0a282880a2428e0a4429c0a782a50ad02b70b242d90b802ee0bd02f00be02f70bc82fb0bcc2f30be82fe0c3432a0d1c36a0e383a70f143d70fa03f70fe03f60fbc3df0f443c80ee43bc0edc3b50f043c50f503ef101041e10f844b117846c11b447a11f047c1204485122c498129c4b913344da13ac4f013dc4fe13ec4f713cc4e913804dd133c4d213544d813a84fd145453b158857716685b417105cd17345d017285d217685e617f061c18cc63a193064e, 44200, 455, 295⟩,
    ⟨300187, 0x1200a805901e00ad03000d203280d3038c0f1045c11e04f012d04d411d047412704c415a059818d05d418c06a01c007441c407ac1da07641b9077c20407dc1ef07e023f08f023109042790a0c25709ac28f0a7426509902910a8828409e82b10b382d70b483050c643200c5032a0d083330cac31e0d1433b0cf43400d303650db03920e1839f0e9c3c40f103b10f643cd0f383aa0f683f10f843db0fd443d10ac42d10e846c11ac449116847411e844211244711210467116048d12b44ac128c4de13d84ef13704f8142c4f513bc4f3144c4fc141c506148053e1530564153455b156857c15f858916845af17305c817805d617b0600188062d18f466119ec68a, 43867, 456, 294⟩,
    ⟨298385, 0x1300cc05d020009602ac0bd033c0cf03300d0034c0dd03b40f103ac0f50424130057017d060c18806701b707081af064017d061419a06d41bd06f01cb07a01fc083422408f824c093423c086821108ac24e098426909ac27e0a682b90b442df0bbc2fb0bec2dd0af02b30b142d80bb02f20bb82ff0c883430d503680e003910e3c3800d903590dac3890e7039d0e743ae0f283df0fd0401103c419106c4010f703d30fa4401104c41e107842f113c473121849812b84bf12e44a1120c478122049e12c44ad12944b513584ed13fc50f1470522149051613e04f0140c51a149452e14e455215c458a1644594169c5c017345cd17405da17985eb17e0609189864a196065b, 43618, 455, 297⟩,
    ⟨291464, 0x7c031011806501dc08e02a80bc03881030440117048812e04c813904cc13104bc12d04bc12b04cc13c04e813e051c16505d8171061c1ac06fc1c707a820c087422308c024b0964248093c254091423b08fc24108d823508f024c094425d09fc2920a4c2ac0b202e90bb02fc0c643280cb83360d203570d5c34a0d2c3500d1033d0d003330cd03390d103520db037a0e443a80ee43d80fec3fa101c41c10ac42f10a84351114439109c4311100434108442910c442f10a443f1140456119447e12784b3130c4e613e04fa142c521147c51314685141448507140050f141c4f8140450e145c51c14a05321510555158457c16545b016f05c9177c5f218006111864631, 43406, 456, 296⟩ ]
  | 151, 150 => [ ⟨307890, 0xd0000000003401c00a8027018c07a030c100044012004b413d04b4108032009c02900c703980fc04ec19f087425f0a3828b0a402800a1423507ac1d3072c1eb07d8205085825a0aa02b90b542fe0c7c3600e283870e2839e0e283650ce42f90a8c2bd0a8c2a20af430c0d443a81028411109c43b10683f90f483a30d943620da03720e2039d0e243b70f603cc0f103b30ebc3a60f443b50e683930e843a70eb439f0e343bb104c44111c048d13004e414004d112a847b11b8457115444a119c4c5143055f16385c4181c63c191c61c18285f317b05dd16b859316945ca17dc61c19086781b047071c6c72a1c4c6fe1b30694195061417dc5f3, 48201, 452, 285⟩,
    ⟨303765, 0x16002c0400150033013c06702bc0b002c00bd02980e403940f704a00f60544198057414b03d80f4042013706d8199073820f08f82940a0029009bc220090421a07681de06cc1ea089424b0a582bb0b8c3330d5c3750e283780db03360cf02de0a2825d08e029b0b443440f0036d0ef83e30f643f10e743800d3c3400e683b00ec03ae0f083e10f1c3d00e5c3600d883430dac3940f284441154422104c3a30e183a10dec3a10e243e6121c4e415d057414684c411a0470105c4060f483c111004c31610601180c63117d05d717a059a15a04e5138c51f15085ae17c860119346901b486f019f4665190060e18dc5de184c5f8189c6a91a546f7, 47729, 452, 286⟩,
    ⟨282957, 0x1c02500d803b015406201c809e03000ec03c80e404941570558156060018206201b206b018105d4196066019a0690198061419806dc1b9069418706a81d6072019d06301ae07c822008141e9082c2600a182930a442960ae02de0bbc2cd0ae02c60b9c2ee0b602c40b582e10bf02e80ba02e00c6c31b0c1c2e60bac2fd0c543230c983190c643360d943920e2c39b0ea03cd0f783f70ff04141088428108045611ec479115044d11dc4a3129446b10ec44211c445f10c0423109c42f107842d10d4441115047311f046511c84a212f04c9135c4f6141852e157c566157857f16985b616c45a1166c5a016945b4166c57715c857515e458d15a054f, 47546, 452, 287⟩,
    ⟨289216, 0x70090040016408702c00d6043413d055c170061c18105d817905e417a05d017a060419e06e41cb07341be06d81b306d819f060c15a04f414805841670590176061419e07441f70838229091c2610a2c2bb0b342de0bc430b0c883440d583580d9c3620da83760dbc3460ca03080bc42f10bbc2d70b1c2de0bc03030c843260c7831d0c8831b0c803280ca033b0d6837b0e883d5100842e116446711f0498129849b124048911e447c11c845d111444510dc440113c44710ec43510e44411148457113444f1174471124c4c013884fb147c53b157c57c163058615f057e162c5a516c45b216e05c817705f3179c5c2169858915f0565150c520, 47492, 453, 286⟩,
    ⟨283609, 0x8405701d007b02280a302f40c403200e203fc12b052015a05b017a06741a50604148052416705e818906a01ad07181ea070c1c307441cd07cc1e007d81fd08b424f099824b0908250095c258092827b0b102d10b382d80b0c2d00ac02be0a7c2880a982d20a482c60af02cc0bf42fe0bd43230cac3440d643260c7c3430ca03600d3034a0e043990ee03bf0f803d20f843e00fb03e1101c43b112c4381134438113841c109442e1094443112042610b443b10d8440107441010c442810d844b112c45b11cc46f11c047c12604b2131c4e513dc51214dc55415c457d16245a516d05bf17445dc1710598165c5a0165059d166059b16cc5b6, 47131, 455, 283⟩,
    ⟨282619, 0xb803900ac043017807d01b409702c00a903bc10004a811004a8162058418c062019906a41cd07dc1fb084423008d4236093825809c025909a025e091024908f8223087424d0a28258095c25c09b0279093c26b085c20d087c21f08041f2080422e090424f09b427b0a6c2c10b202c20c443720e3c3940e983960f183e710103ab0e9c3ce0fbc411100042010d042010d4426104841310b043a0ffc415110c46a11c045f110c42c107041a0fe03e310643fe103c3f11000415102843210fc442112045911d845e12104a512984c81344509143c52f154455b158458016885ab16ac5b6176c5d717d05ee17385f417a460917a0600, 47043, 457, 280⟩,
    ⟨283697, 0x9005002500e8053019807302440a802e00cc03b80fd0458138059017506581a807041cd079c1fd085421e08a023d092c25509742650988262097826c0940264094c26108cc23e08ac23708b4221086422308642220878217086821f08d4221093024a09cc2620a2c2900b082c00bb02f80c7832a0d603600e1c3910ea83c40f283f41008429103843110bc44710f44541108459111045a1120455110444610d8426108842510a0415104840010043f110104020ff03f91048409106841d10b843610f84441174476122c4ab13144d813c851914b453c153c56615e4589166c5ba17205cf17685e917e45ff180c6051808600181060d, 47112, 457, 281⟩,
    ⟨293684, 0x5c0350048011007401600e00260084038015408d02cc0d803e411c04c014c05ac179062019b06fc1d907bc204089424409c82900a1427e0a5c2880a1c2560944250091824408f825109602620920259093026c0950247095025a094425c097027e0a442840ab028b0a982a40ac02a30adc2c30b202ea0c1834f0d303730de439f0f083d70f683e90f80405108041c111c44b11b447712844ac13004981250491120847810d842a1064422107840d100440d0fe43f70f943e40ff03f50ff040c1074438119047312584ac13444db13a450914705261468537153457a16b85b617385df17505f117e860c181860217f8630192864f198065a1a00692, 46750, 454, 288⟩,
    ⟨295995, 0xe00bc01b000001f0098028010008903140c903800da03100be03340f103f4131058c16905e017d05e017d06b01ea081c22c092c24408641f807841e40808239099827c09cc273098824108bc24109882640a2c2b20a7427e09ac276093c2480a1027f09a02870a3c26e0a502ce0b202980adc2e40b602ec0d1c3590cf83680ea43a50e583c80fac3dc0f543f910a04100f9c3ff10383f0109447411584571184434102c424111c46312284bd12d048c11c4450109440b107042d110444d11a846b10e443c113845f11c449212dc4bd13484e413dc51514a452e14d854e1590575164459416b05bf1750605183460517cc6241954645197c65c18fc621182c60b, 46256, 452, 293⟩,
    ⟨299682, 0x2008806702700a7032810104c814a056413b04a413a051812f03e80e403c4108048413f059c1a1076820b085020b080c21108241f6078c2050878220087c23c09c82a90b502d30b942e00bbc2ea0b382a40a542a40a2826708f8246094026509ac2700a142b90bc830b0c6c3260d283620dbc3540d143440d503630dcc3920ef83e3100c41610e444a118445310bc3ff0f883e70f283b20e743ce0fbc42610f844c112447512684a0126c48611f047311c84501128445116446111b847711e849012d84d413b4501146c52914e452d14a052814ac52e147c53b157058d16d45d217e462d195867219e8665197c66e19d864617b45d1174c5e8, 46026, 456, 286⟩,
    ⟨302464, 0x9009b02f0093025805601a40c902e009002c00ec03f011103cc0f1052816c060814503d010003ac12a056815305d818006781e208201e807d0232094025c092c1ec077821f0a082d90ab42b00b302ae0b2c2b80a8029c0b002c60ad42ab0a1028e0a9c2a50ab429909b82990ad02ce0b182b50c403400d5c3620d0033e0de03c80e283550d8037b0f70431112043e104841510e442510c84020f8840310684230fe83e60fc045a13004841180432108844010d843310e84501244486113445d11c8491128c4c412984a513784e414c053a1484549150456015d0567152c548163c5d1169858a167c5da183862a18945fd18705ee17805f41770635197063018c8647, 45597, 452, 295⟩,
    ⟨284461, 0x1401000a4041018407402500bb03b010d04d0146057016c063019e06701c107281eb07c420207fc1ef07f81f107a41d5070c1a206781980628194063417b05f818c06401ad07201d30754201091427c0a2028409d828e0b242bb0b742fd0c103230d383540d9835e0dc83290c883320cec3570cc03410c683640e503840cb02f30b643060c6c3170c703130cf03730e2c3900f203cd0f603d9103c43c11c047d12644a913104d713044b612cc4a512784b1126c4921200482121047b124847011c045e118c454118446d11bc47e120448412704b812f04dd13fc51614d456015c4580167c5bc16f45d017685dd17ac601181460e1844610, 45479, 458, 284⟩,
    ⟨292000, 0x1e0120059019c09402f40df047c142051c15d05e81a106e01c807381e807cc200086420007e81fe07b41c306d41b606d819e06b419a06a81a906e81bd073c1d6079420107bc20b089c24d096826d09f829e0a7c2c30b802f60be83200cc03430d0c3440d803660dbc3660de43680dbc3740dcc3760da035f0d543450c883170c7431e0c6c3250cbc3500d543780e603c20f303f0103441a10dc44b122c4a712e84b713ac4d513a44eb13844cc13304bd12f8494121048b123447f117c46811884671198480121c49212b84be130c4db13d45001438527150855b15c458d16645a917105e817d85f7181461e18a8645196c65c1978663, 45385, 460, 281⟩,
    ⟨295357, 0x1600e8047019407b01b806d01f808b026c0ba03040be03380ed03d810e04a812e04c4143054814f059c178063019506ac1ac07181e307b4202084820207f0205081c1ff080820e07fc200080c20f082c22608a021e08a022808b024b09bc2860a602b80b342e00c2832c0cdc3350d0032b0ce834d0d1434e0d483480d083480d3c34d0d3c3550d3c33f0d1835b0d783810e5038e0e903b20f043de0fdc3f20fdc40710304121084438110444a119046411b448612444a012b44a7125849f128449e12944b112a049812944ad12944b612f84ae12b44b012d04c913b04ff1468530151055915e859616a45ad169c5a216905b916fc5cc17345c4173c5f1181c623190864a, 44997, 452, 298⟩,
    ⟨0, 0, 0, 0, 0⟩,
    ⟨286178, 0x7c05801f409403080f0045014605b416e05b818e06941ae06881ab06741540574139048012a043014b046c11a061813e05ac19a05701d407101e20954215098029c09282790a042520a50280098c2b50ac02bc0c202990a802c60a542cd0a0c2820ab02b10b142c80a942a80aac2b70aac2dd0bfc3420e3438c0edc3b40fa83e60f904060fbc41510c83fa0fdc3c90ed43d60dc037e0dec34e0df83b80e243b70f083c010dc42110c049d11704b2140c49514004d212e04ff12984cd143c4c913a04dd13084df13244c312a049013304e9138c4ea13f44fb139c4e1138c4e8141c536154456516545ce179c5f4180860818186111874616, 44422, 460, 284⟩,
    ⟨294140, 0x80000000000000000000180100094032013405f01ec09202b40c5037c0fe04501280520156057417306101810624195066c1990660194064018b060417805f4184061419106701a806e01c507401e5080821b08d425b09e028d0aac2be0afc2c80b602d60b382d00b4c2c90af42b60ab82aa0a9429f0a9c2b10adc2c60b642eb0c083220cec34f0dbc38b0e603a80ee43c10f3c3df0f883e60fcc3f80fa83e10f843d70f2c3c80f203ce0f483d30f6c3e50fa83f21010416109c44811a847c12544b8132c4d7139c4f413f0501140c4f913d84f413944d613504cd13184c112fc4c0131c4ce13604f0141c51d14ec55a159857f16605a216b05bb17305e017c0605186c62d18d064518fc64c, 44268, 449, 307⟩,
    ⟨295735, 0x1c01d00dc048018407e02540ae03000c6030c0c4030c0c403400d6036c0ec042812f0548172061819706a81bd071c1c006c81a906801990658194064018b064c1a406e01c9079c208088c245099027709f828209f827709d82810a142860a3c29f0ac02bc0b1c2ce0b582e00bc83000c0c2fe0bf03000c082fe0be42fd0c143160cc03510dc438f0ebc3cd0f883ea0fbc3ee0f9c3db0f543d40f403c30ee03b50ed43be0f303e00fcc40b10b8452119c47211dc47e1208486121848011fc48912584a412e44c313284d813944f313ec4fb13e84f813e84f713c84eb137c4d813704ec1424527151856016005a316dc5c517305c817005c617305cd17845f617f061118a8631, 43937, 453, 300⟩,
    ⟨295428, 0x1f012806e022409402d00de041811f046810e0458139049c11904080f00400125049413c051817306681c407201bc06c01ba07181c7071c1cf073c1d107781ee080c20908cc23c09682840a7028f09c825e0968262098025509182590a3c2c30b142cb0b502f60c8833c0cec3250cbc3420d1832a0c302fd0c0831f0d103540da83850e8c3ae0ed43c10ee03b10ea83b20ee43c60f2c3c10ee43d40ff841a10884331138472126848a119c43910f044a112843910bc43e1178493127c4a012904c613a8509142050c13f050413f84f313884da135c4e8141c521151055a157c567159856215ec56815b055f161859216945ae17005d91810632193464c199865b, 43623, 457, 293⟩,
    ⟨291490, 0x1b00f805602100a902bc0b703300ef0414127054813e049012e04a012204bc14804f012404d813f04c81420540158057817906641a606f81d507701e307c822e0948254099425b092023d096825708ec24b094023208c0244093424d09a02890a242ac0b782f00bd02f30c083140ca034f0d683600d0434b0d6432d0cfc3620cf43290d0033b0ca83550df837d0e783b70f3c3dc0fc04101020409104442810e0440113c44c109441f10a042710904391120422107443810d444c11dc491124c4ac139c4ee13ec5081428509143c52514a851b146050b13c44e013b8513144c5171480517145452a15585601588587163859d17085cf17845e418046241888642, 43368, 457, 294⟩,
    ⟨295158, 0x1c00000000310110037015406a02140a502840bc03480ed040011704cc13b04d815b059016b0584154056014105001300500151055815e05c018306901c607a81f307ec21a088423108c0243094025a09642520954265098426309882580964254098425a09cc2910ab02c10b442e70c403300d183490d4035c0d2834e0d1c34a0d2034b0d1833b0cf83540d7836c0db836f0e243920e8c3a70f2c3e80ff0410108042911044511164452112044510b842d106041b10a043410bc430111446711f049812a44b213244ce13904e813f4509145451d144c50f1498527147c511143451013d050413dc509148852d154055a15b458a16a85d317285cf17e05f71868607181862818cc62d, 43137, 453, 303⟩,
    ⟨299444, 0xcc06000cc029009c04202e00d902c809d02b00e203c8113045010b045411f053816b05a0175063c17b058815e05d0184062c17a05b416506441e0083020107681de082c24b098824d087420a08a826f0a40284096825509c42960a942970a182740a082950ac42c30b682f10c2830b0c6c3390d8436a0d603300c7c3360d8c3800d9c3410cc835e0e683c50ebc3830d9c38b0f1c3ef0f883cb0f0c3ea109c44a114043e10d4435110c44610fc43210d443410c442e1154481127c49a122848912784d313d04ed12e44a3133051614ec52f14104f213f452f154053e13fc4dd13ec52315105471534551159458916c85b216d85c317c45ea17485ee187c658191c64018a8634, 42818, 455, 300⟩ ]
  | _, _ => []
private def packingTable (b c x : ℕ) : PackingWitness :=
  (packingRow b c)[x-fourthFloor b c]?.getD ⟨0,0,0,0,0⟩

private def packedWeightWord (b c x : ℕ) : ℕ :=
  let cert := packingTable b c x
  wordOfWeights (600+(159+b+c+x)) cert.half cert.start cert.count

private def remainingSquares (b c x : ℕ) : ℕ := (packingTable b c x).need

private def packingCase (b c x : ℕ) : Bool :=
  let cert := packingTable b c x
  (cert.need == 0) || packingCheckPacked [159,b,c,x] 5 300 cert.level
    (packedWeightWord b c x) cert.need

private theorem packingNeed_sound (b c x : ℕ) {R A : Finset ℕ} (hd : DistinctSums A)
    (hnd : [159,b,c,x].Nodup) (hdis : Disjoint [159,b,c,x].toFinset R)
    (hA : [159,b,c,x].toFinset ∪ R = A) (hR : R.card = 5)
    (hcert : packingCase b c x = true) : remainingSquares b c x ≤ sqSum R := by
  change ((remainingSquares b c x == 0) ||
    packingCheckPacked [159,b,c,x] 5 300 (packingTable b c x).level
      (packedWeightWord b c x) (remainingSquares b c x)) = true at hcert
  rcases Bool.or_eq_true_iff.mp hcert with hz | h
  · have hzero : remainingSquares b c x = 0 := by simpa using hz
    simpa only [hzero] using (Nat.zero_le (sqSum R))
  · obtain ⟨hl,hc,hr⟩ := packingCheckPacked_rows h
    exact packing_sound (xs := [159,b,c,x]) (A := A) (R := R) (k := 5) (L := 300)
      (level := (packingTable b c x).level) (need := remainingSquares b c x)
      (scaledDigit (packedWeightWord b c x)) hnd hdis hA hd hR hl hc hr



/-- The bit at index `j` is clear only if the prefix realizes the signed
difference `j - c`. The invariant applies throughout the stored interval. -/

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_136 (x : ℕ) (hx : 134 ≤ x) (hX : x < 136) :
    packingCase 150 136 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_137 (x : ℕ) (hx : 134 ≤ x) (hX : x < 137) :
    packingCase 150 137 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_138 (x : ℕ) (hx : 133 ≤ x) (hX : x < 138) :
    packingCase 150 138 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_139 (x : ℕ) (hx : 133 ≤ x) (hX : x < 139) :
    packingCase 150 139 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_140 (x : ℕ) (hx : 133 ≤ x) (hX : x < 140) :
    packingCase 150 140 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_141 (x : ℕ) (hx : 134 ≤ x) (hX : x < 141) :
    packingCase 150 141 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_142 (x : ℕ) (hx : 134 ≤ x) (hX : x < 142) :
    packingCase 150 142 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_143 (x : ℕ) (hx : 132 ≤ x) (hX : x < 143) :
    packingCase 150 143 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_144 (x : ℕ) (hx : 132 ≤ x) (hX : x < 144) :
    packingCase 150 144 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_145 (x : ℕ) (hx : 132 ≤ x) (hX : x < 145) :
    packingCase 150 145 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_146 (x : ℕ) (hx : 128 ≤ x) (hX : x < 146) :
    packingCase 150 146 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_147 (x : ℕ) (hx : 128 ≤ x) (hX : x < 147) :
    packingCase 150 147 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_148 (x : ℕ) (hx : 129 ≤ x) (hX : x < 148) :
    packingCase 150 148 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_150_149 (x : ℕ) (hx : 129 ≤ x) (hX : x < 149) :
    packingCase 150 149 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_136 (x : ℕ) (hx : 134 ≤ x) (hX : x < 136) :
    packingCase 151 136 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_137 (x : ℕ) (hx : 134 ≤ x) (hX : x < 137) :
    packingCase 151 137 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_138 (x : ℕ) (hx : 133 ≤ x) (hX : x < 138) :
    packingCase 151 138 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_139 (x : ℕ) (hx : 133 ≤ x) (hX : x < 139) :
    packingCase 151 139 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_140 (x : ℕ) (hx : 133 ≤ x) (hX : x < 140) :
    packingCase 151 140 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_141 (x : ℕ) (hx : 134 ≤ x) (hX : x < 141) :
    packingCase 151 141 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_142 (x : ℕ) (hx : 134 ≤ x) (hX : x < 142) :
    packingCase 151 142 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_143 (x : ℕ) (hx : 132 ≤ x) (hX : x < 143) :
    packingCase 151 143 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_144 (x : ℕ) (hx : 131 ≤ x) (hX : x < 144) :
    packingCase 151 144 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_145 (x : ℕ) (hx : 131 ≤ x) (hX : x < 145) :
    packingCase 151 145 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_146 (x : ℕ) (hx : 127 ≤ x) (hX : x < 146) :
    packingCase 151 146 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_147 (x : ℕ) (hx : 127 ≤ x) (hX : x < 147) :
    packingCase 151 147 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_148 (x : ℕ) (hx : 127 ≤ x) (hX : x < 148) :
    packingCase 151 148 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_149 (x : ℕ) (hx : 128 ≤ x) (hX : x < 149) :
    packingCase 151 149 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_151_150 (x : ℕ) (hx : 128 ≤ x) (hX : x < 150) :
    packingCase 151 150 x = true := by interval_cases x <;> decide +kernel

private def FreeMask (P : Finset ℕ) (c F : ℕ) : Prop :=
  ∀ j ≤ 2*c, F.testBit j = false →
    ∃ S ⊆ P, ∃ T ⊆ P, j + T.sum id = c + S.sum id

private def lowMask (n : ℕ) : ℕ := 2^n - 1

private def blank (c : ℕ) : ℕ := 2^(c+1) * lowMask c + lowMask c

private theorem blank_sound (c : ℕ) : FreeMask ∅ c (blank c) := by
  have hlow : lowMask c < 2^(c+1) := by
    unfold lowMask
    rw [pow_succ]
    have hp := Nat.two_pow_pos c
    omega
  intro j hj hb
  rw [blank, Nat.testBit_two_pow_mul_add _ hlow] at hb
  have h : j = c := by
    unfold lowMask at hb
    split_ifs at hb <;>
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hb <;> omega
  exact ⟨∅, subset_rfl, ∅, subset_rfl, by simpa using h⟩

/-- Translate the mask into coordinates centered at `d`, retaining only
the signs needed by the shorter remainder. The old center is at least
`d+a`, so all three translations are right shifts. -/
private def extend (F c d a : ℕ) : ℕ :=
  let margin := c - d
  ((F >>> (margin-a)) &&& (F >>> margin) &&& (F >>> (margin+a))) &&& lowMask (2*d+1)

private theorem extend_sound {P : Finset ℕ} {F c d a : ℕ}
    (hF : FreeMask P c F) (hca : d+a ≤ c) (ha : a ∉ P) :
    FreeMask (insert a P) d (extend F c d a) := by
  intro j hj hb
  simp only [extend, Nat.testBit_and, Nat.testBit_shiftRight, lowMask,
    Nat.testBit_two_pow_sub_one, decide_eq_true (show j < 2*d+1 by omega),
    Bool.and_true, Bool.and_eq_false_iff] at hb
  rcases hb with (hl | hm) | hr
  · obtain ⟨S,hS,T,hT,he⟩ := hF (c-d-a+j) (by omega) hl
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    rw [sum_insert (fun h => ha (hS h)), id_eq]
    change j + T.sum id = d + (a+S.sum id)
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := hF (c-d+j) (by omega) hm
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),by omega⟩
  · obtain ⟨S,hS,T,hT,he⟩ := hF (c-d+a+j) (by omega) hr
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    rw [sum_insert (fun h => ha (hT h)), id_eq]
    change j + (a+T.sum id) = d + S.sum id
    omega

private def prefixMask : List ℕ → ℕ → ℕ
  | [], c => blank c
  | a :: xs, c => extend (prefixMask xs (c+a)) (c+a) c a

private theorem prefixMask_sound (xs : List ℕ) (hn : xs.Nodup) (c : ℕ) :
    FreeMask xs.toFinset c (prefixMask xs c) := by
  induction xs generalizing c with
  | nil => exact blank_sound c
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hn
    simpa only [prefixMask, List.toFinset_cons] using
      extend_sound (ih htail (c+a)) (le_refl (c+a)) (by simpa using ha)

private theorem mask_allows {A P : Finset ℕ} {c F x : ℕ} (hd : DistinctSums A)
    (hx : x ≤ c) (hP : P ⊆ A) (hF : FreeMask P c F) (hxP : x ∉ P)
    (hxA : x ∈ A) : F.testBit (c-x) = true := by
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (c-x) (by omega) (by simpa using hb)
  have hS' : insert x S ⊆ A := insert_subset_iff.mpr ⟨hxA,hS.trans hP⟩
  have hsum : (insert x S).sum id = T.sum id := by
    rw [sum_insert (fun h => hxP (hS h)), id_eq]
    change x + S.sum id = T.sum id
    omega
  have heq := hd _ hS' _ (hT.trans hP) hsum
  exact hxP (hT (heq ▸ mem_insert_self x S))

private def opts (F c hi : ℕ) : ℕ := (F >>> (c-(hi-1))) &&& lowMask (hi-1)

private theorem opts_bit {F c hi x : ℕ} (hx : 0 < x) (hlt : x < hi)
    (hbound : hi-1 ≤ c) (hbit : F.testBit (c-x) = true) :
    (opts F c hi).testBit (hi-1-x) = true := by
  have he : c - (hi-1) + (hi-1-x) = c-x := by omega
  simp [opts, lowMask, Nat.testBit_and, Nat.testBit_shiftRight, he, hbit,
    show hi-1-x < hi-1 by omega]


private theorem lowBit (b i : ℕ) (hb : (b+1).testBit i = true) :
    ((b+1) &&& b).testBit i = true ∧ b+1-((b+1) &&& b) ≤ 2^i ∨
      b+1-((b+1) &&& b) = 2^i := by
  induction b using Nat.strong_induction_on generalizing i with
  | h b ih =>
    by_cases hodd : b % 2 = 0
    · have he : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        cases j with
        | zero => simp [Nat.testBit_and, Nat.testBit_zero, hodd]
        | succ j =>
          have hdiv : (b+1)/2 = b/2 := by omega
          rw [Nat.testBit_and]
          simp [Nat.testBit_succ, hdiv]
      by_cases hi : i = 0
      · right; simp [he,hi]
      · left
        have hbit : b.testBit i = true := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
          simpa only [Nat.testBit_succ, show (b+1)/2=b/2 by omega] using hb
        exact ⟨by rwa [he], by rw [he]; have := Nat.two_pow_pos i; omega⟩
    · let k := b/2
      have hk : b = 2*k+1 := by dsimp [k]; omega
      have h1 : (b+1)/2=k+1 := by omega
      have h2 : b/2=k := rfl
      have he : (b+1) &&& b = 2 * ((k+1) &&& k) := by
        apply Nat.eq_of_testBit_eq
        intro j
        cases j with
        | zero => simp [Nat.testBit_and, Nat.testBit_zero, show (b+1)%2=0 by omega]
        | succ j =>
          rw [Nat.testBit_and]
          simp only [Nat.testBit_succ, h1, h2,
            show 2 * ((k+1) &&& k) / 2 = (k+1) &&& k by omega]
          exact (Nat.testBit_and _ _ _).symm
      have he' : b+1-((b+1) &&& b) = 2 * (k+1-((k+1) &&& k)) := by rw [he]; omega
      cases i with
      | zero => simp [Nat.testBit_zero, show (b+1)%2=0 by omega] at hb
      | succ i =>
        rw [Nat.testBit_succ, h1] at hb
        rcases ih k (by omega) i hb with h | h
        · left
          constructor
          · simpa only [he,Nat.testBit_succ,
              show 2*((k+1) &&& k)/2=(k+1) &&& k by omega] using h.1
          · rw [he', pow_succ]; omega
        · right; rw [he',h,pow_succ]; omega

/-- The residues of `2^0, ..., 2^159` modulo 163 are distinct. The table
stores their exponents as bytes, indexed by residue. -/
private def decodeTable : ℕ := 0x5152145360159a5479618016849b23558a7a2c625d815a176f853c9c1a249656438b077b722d47634f5e7782885b6d1841704d863f3d8f9d911b36259f97205793446a8c1d080b7c3873322e27480e640050135f99787f8322892b5c596e3b1995420671464e76876c404c3e8e90359e1f92691c0a3731260d0012987e212a583a940545756b4b8d341e6809300c117d293904744a33672f10280349660f0265010000

private def decode (p : ℕ) : ℕ := (decodeTable >>> (8*(p % 163))) % 256

private theorem decode_pow (i : Fin 160) : decode (2^i.val) = i.val := by
  have h : ∀ j : Fin 160, decode (2^j.val) = j.val := by decide +kernel
  exact h i

private theorem lowBit_pow (b : ℕ) : ∃ i, b+1-((b+1) &&& b) = 2^i := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hodd : b % 2 = 0
    · exact ⟨0, (lowBit b 0 (by simp [Nat.testBit_zero, show (b+1)%2=1 by omega])).resolve_left
        (by simp [Nat.testBit_and, Nat.testBit_zero, hodd])⟩
    · let k := b/2
      have hk : b = 2*k+1 := by dsimp [k]; omega
      obtain ⟨i, hi⟩ := ih k (by omega)
      have he : (b+1) &&& b = 2 * ((k+1) &&& k) := by
        apply Nat.eq_of_testBit_eq
        intro j
        cases j with
        | zero => simp [Nat.testBit_and, Nat.testBit_zero, show (b+1)%2=0 by omega]
        | succ j =>
          rw [Nat.testBit_and]
          simp only [Nat.testBit_succ, show (b+1)/2=k+1 by omega,
            show b/2=k from rfl, show 2*((k+1) &&& k)/2=(k+1) &&& k by omega]
          exact (Nat.testBit_and _ _ _).symm
      exact ⟨i+1, by rw [pow_succ, he, ← hi]; omega⟩

/-- Traverse options from largest element to smallest. Since the square
bound is monotone in that element, we can stop when the bound fails. -/
private def scan (hi need : ℕ) (cap : ℕ → ℕ) (next : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun bits => !(bits == 0))
    (fun _ recur bits =>
      bif bits == 0 then false else
        let rest := bits &&& (bits-1)
        let x := hi - 1 - decode (bits-rest)
        bif Nat.ble need (cap x) then next x || recur rest else false)
    fuel


private theorem scan_succ (hi need : ℕ) (cap : ℕ → ℕ) (next : ℕ → Bool) (fuel bits : ℕ) :
    scan hi need cap next (fuel+1) bits =
      (bif bits == 0 then false else
        let rest := bits &&& (bits-1)
        let x := hi-1-decode (bits-rest)
        bif Nat.ble need (cap x) then next x || scan hi need cap next fuel rest else false) := rfl

private theorem scan_complete {hi need : ℕ} {cap : ℕ → ℕ} {next : ℕ → Bool} {i x : ℕ}
    (mono : Monotone cap) (hi160 : hi ≤ 160) (hix : i+x = hi-1) (hneed : need ≤ cap x) (hx : next x = true)
    (fuel bits : ℕ) (hb : bits.testBit i = true) : scan hi need cap next fuel bits = true := by
  induction fuel generalizing bits with
  | zero =>
    cases bits with
    | zero => simp at hb
    | succ b => rfl
  | succ fuel ih =>
    cases bits with
    | zero => simp at hb
    | succ b =>
      let rest := (b+1) &&& b
      obtain ⟨j, hj⟩ := lowBit_pow b
      have hbit := lowBit b i hb
      have hji : j ≤ i := by
        have hp : (2:ℕ)^j ≤ 2^i := by
          rcases hbit with h | h <;> omega
        exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hp
      have hj160 : j < 160 := by omega
      have hdecode : decode (b+1-((b+1) &&& b)) = j := by
        rw [hj]
        exact decode_pow ⟨j,hj160⟩
      have hbig : x ≤ hi-1-j := by omega
      have hcap : Nat.ble need (cap (hi-1-j)) = true :=
        Nat.ble_eq_true_of_le (hneed.trans (mono hbig))
      have hzero : (b+1 == 0) = false := by simp
      simp only [scan_succ, hzero, Bool.cond_false, Nat.add_sub_cancel, hdecode, hcap, Bool.cond_true]
      rcases hbit with h | h
      · have hr : rest.testBit i = true := h.1
        rw [ih _ hr, Bool.or_true]
      · have he : j = i := by
          exact (pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)) (hj.symm.trans h)
        have hval : hi-1-j = x := by omega
        simp [hval,hx]



private def positiveOptions (F c hi : ℕ) : ℕ :=
  (F >>> (c+1)) &&& lowMask (hi-1)

private def minimumGap (F c hi : ℕ) : ℕ :=
  let bits := positiveOptions F c hi
  bif bits == 0 then hi else 1 + decode (bits-(bits &&& (bits-1)))

/-- If two prospective elements differ by a realized difference of the
prefix, their singleton translates of the prefix subset sums intersect. -/
private theorem mask_separation {A P : Finset ℕ} {c F x y : ℕ} (hd : DistinctSums A)
    (hyx : y < x) (hcap : x-y ≤ c) (hP : P ⊆ A) (hF : FreeMask P c F)
    (hxP : x ∉ P) (hyP : y ∉ P) (hxA : x ∈ A) (hyA : y ∈ A) :
    F.testBit (c+(x-y)) = true := by
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (c+(x-y)) (by omega) (by simpa using hb)
  have hsum : (insert x T).sum id = (insert y S).sum id := by
    rw [sum_insert (fun h => hxP (hT h)), sum_insert (fun h => hyP (hS h)), id_eq, id_eq]
    change x+T.sum id = y+S.sum id
    omega
  have heq := hd _ (insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩)
    _ (insert_subset_iff.mpr ⟨hyA,hS.trans hP⟩) hsum
  have hmem : x ∈ insert y S := heq ▸ mem_insert_self x T
  exact (mem_insert.mp hmem).elim (fun h => (ne_of_gt hyx) h) (fun h => hxP (hS h))

private theorem minimumGap_le {F c hi d : ℕ} (hhi : hi ≤ 160)
    (hd : 0 < d) (hD : d < hi) (h : F.testBit (c+d) = true) :
    minimumGap F c hi ≤ d := by
  have he : c+1+(d-1) = c+d := by omega
  have hb : (positiveOptions F c hi).testBit (d-1) = true := by
    simp [positiveOptions, lowMask, Nat.testBit_shiftRight, he, h, show d-1 < hi-1 by omega]
  unfold minimumGap
  generalize hbits : positiveOptions F c hi = bits at hb ⊢
  cases bits with
  | zero => simp at hb
  | succ b =>
    change (bif b+1 == 0 then hi else 1+decode (b+1-((b+1) &&& b))) ≤ d
    obtain ⟨j,hj⟩ := lowBit_pow b
    have hpow : (2:ℕ)^j ≤ 2^(d-1) := by
      rcases lowBit b (d-1) hb with h | h <;> omega
    have hle := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hpow
    have hbound : j < 160 := by omega
    have ht := decode_pow ⟨j,hbound⟩
    have hz : (b+1 == 0) = false := by simp
    rw [hz, Bool.cond_false, hj]
    change 1+decode (2^j) ≤ d
    change decode (2^j) = j at ht
    omega

private def spacedSquares : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, x, g => x*x + spacedSquares k (x-g) g

private theorem spacedSquares_mono (k g : ℕ) : Monotone (fun hi => spacedSquares k hi g) := by
  intro x y h
  induction k generalizing x y with
  | zero => exact le_refl _
  | succ k ih =>
    apply Nat.add_le_add (Nat.mul_le_mul h h)
    apply ih
    exact Nat.sub_le_sub_right h _

private theorem sqSum_le_spaced (k hi g : ℕ) (R : Finset ℕ) (hcard : R.card = k)
    (hle : ∀ x ∈ R, x ≤ hi) (hgap : ∀ x ∈ R, ∀ y ∈ R, y < x → g ≤ x-y) :
    sqSum R ≤ spacedSquares k hi g := by
  induction k generalizing hi R with
  | zero => simp [card_eq_zero.mp hcard, sqSum, spacedSquares]
  | succ k ih =>
    have hn : R.Nonempty := card_pos.mp (by omega)
    let x := R.max' hn
    have hx : x ∈ R := max'_mem _ _
    have hxi := hle x hx
    have hg (y : ℕ) (hy : y ∈ R.erase x) : y ≤ hi-g := by
      have hyR := mem_of_mem_erase hy
      have hyx : y < x := lt_of_le_of_ne (le_max' R y hyR) (mem_erase.mp hy).1
      have := hgap x hx y hyR hyx
      omega
    have hR : (R.erase x).card = k := by rw [card_erase_of_mem hx,hcard]; omega
    have hc := ih (hi-g) (R.erase x) hR hg
      (fun y hy z hz => hgap y (mem_of_mem_erase hy) z (mem_of_mem_erase hz))
    have hs : sqSum (R.erase x) + x*x = sqSum R := by
      simpa only [sqSum,pow_two] using sum_erase_add R (fun z => z*z) hx
    rw [← hs, spacedSquares, Nat.add_comm (hi*hi)]
    exact Nat.add_le_add hc (Nat.mul_le_mul hxi hxi)


/-- The first set bit is the largest permitted element in these coordinates. -/
private def largestOption (hi bits : ℕ) : ℕ :=
  hi-1-decode (bits-(bits &&& (bits-1)))

private theorem le_largestOption {hi bits x : ℕ} (hhi : hi ≤ 160)
    (hx : x < hi) (hb : bits.testBit (hi-1-x) = true) :
    x ≤ largestOption hi bits := by
  cases bits with
  | zero => simp at hb
  | succ b =>
    obtain ⟨j, hj⟩ := lowBit_pow b
    have hp : (2:ℕ)^j ≤ 2^(hi-1-x) := by
      rcases lowBit b (hi-1-x) hb with h | h <;> omega
    have hjx := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hp
    have hj160 : j < 160 := by omega
    have hdecode := decode_pow ⟨j, hj160⟩
    change decode (2^j) = j at hdecode
    change x ≤ hi-1-decode (b+1-((b+1) &&& b))
    rw [hj, hdecode]
    omega

/-- The score is one plus a square-sum upper bound for spaced choices.
Zero records that the options run out before all choices are made. -/
private def greedyScore : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | k+1, hi, bits, g =>
    bif bits == 0 then 0 else
      let x := largestOption hi bits
      let nextHi := x+1-g
      let rest := greedyScore k nextHi (bits >>> (hi-nextHi)) g
      bif rest == 0 then 0 else rest+x*x

private theorem greedyScore_bound (k hi bits g : ℕ) (R : Finset ℕ)
    (hhi : hi ≤ 160) (hcard : R.card = k)
    (hlt : ∀ z ∈ R, z < hi) (hbits : ∀ z ∈ R, bits.testBit (hi-1-z) = true)
    (hgap : ∀ y ∈ R, ∀ z ∈ R, z < y → g ≤ y-z) :
    sqSum R + 1 ≤ greedyScore k hi bits g := by
  induction k generalizing hi bits R with
  | zero => simp [card_eq_zero.mp hcard, sqSum, greedyScore]
  | succ k ih =>
    have hn : R.Nonempty := card_pos.mp (by omega)
    let y := R.max' hn
    have hy : y ∈ R := max'_mem _ _
    let x := largestOption hi bits
    let nextHi := x+1-g
    have hxy : y ≤ x := le_largestOption hhi (hlt y hy) (hbits y hy)
    have hxhi : x < hi := by
      have hh := hlt y hy
      dsimp [x, largestOption]
      omega
    have hnextHi : nextHi ≤ hi := by dsimp [nextHi]; omega
    have hb : (bits == 0) = false := by
      have hz : bits ≠ 0 := by
        intro he
        have ht := hbits y hy
        simp [he] at ht
      simpa using hz
    have hlt' (z : ℕ) (hz : z ∈ R.erase y) : z < nextHi := by
      have hzR := mem_of_mem_erase hz
      have hzy : z < y := lt_of_le_of_ne (le_max' R z hzR) (mem_erase.mp hz).1
      have hg := hgap y hy z hzR hzy
      dsimp [nextHi]
      omega
    have hbits' (z : ℕ) (hz : z ∈ R.erase y) :
        (bits >>> (hi-nextHi)).testBit (nextHi-1-z) = true := by
      rw [Nat.testBit_shiftRight, show hi-nextHi+(nextHi-1-z) = hi-1-z by
        have := hlt' z hz; omega]
      exact hbits z (mem_of_mem_erase hz)
    have hrestCard : (R.erase y).card = k := by
      rw [card_erase_of_mem hy, hcard]
      omega
    let rest := greedyScore k nextHi (bits >>> (hi-nextHi)) g
    have hr : sqSum (R.erase y) + 1 ≤ rest :=
      ih nextHi (bits >>> (hi-nextHi)) (R.erase y) (hnextHi.trans hhi)
        hrestCard hlt' hbits'
        (fun a ha b hb h => hgap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) h)
    have hr0 : (rest == 0) = false := by
      have h : rest ≠ 0 := by omega
      simpa using h
    have hs : sqSum (R.erase y) + y*y = sqSum R := by
      simpa only [sqSum, pow_two] using sum_erase_add R (fun z => z*z) hy
    rw [greedyScore, hb, Bool.cond_false]
    change sqSum R + 1 ≤ (bif rest == 0 then 0 else rest+x*x)
    rw [hr0, Bool.cond_false]
    have hsq : y*y ≤ x*x := Nat.mul_le_mul hxy hxy
    omega


/-- The projection needed immediately after choosing `x`. Each possible
second element must avoid a difference of the old prefix at its own value
and at both its sum and its difference with `x`. -/
private def nextOptions (F c x : ℕ) : ℕ :=
  lowMask (x-1) &&& (F >>> (c+1)) &&& (F >>> (c-(x-1))) &&& (F >>> (c-(x-1)-x))

private theorem nextOptions_eq (F c d x : ℕ) (hp : 0 < x)
    (h1 : x-1 ≤ d) (h2 : d+x ≤ c) :
    nextOptions F c x = opts (extend F c d x) d x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < x-1
  · have htop : d-(x-1)+i < 2*d+1 := by omega
    have ha : c-d-x+(d-(x-1)+i) = c-(x-1)-x+i := by omega
    have hb : c-d+(d-(x-1)+i) = c-(x-1)+i := by omega
    have hc : c-d+x+(d-(x-1)+i) = c+1+i := by omega
    simp only [nextOptions, opts, extend, Nat.testBit_and, Nat.testBit_shiftRight,
      lowMask, Nat.testBit_two_pow_sub_one, hi, htop, decide_true, Bool.true_and,
      Bool.and_true, ha, hb, hc]
    ac_rfl
  · simp [nextOptions, opts, lowMask, Nat.testBit_and, hi]

private def nextOptionsFrom (F c hi bits x : ℕ) : ℕ :=
  (bits >>> (hi-x)) &&& (F >>> (c+1)) &&& (F >>> (c-(x-1)-x))

private theorem nextOptionsFrom_eq (F c hi x : ℕ) (hx : x ≤ hi)
    (hcenter : hi-1 ≤ c) (hp : 0 < x) :
    nextOptionsFrom F c hi (opts F c hi) x = nextOptions F c x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi' : hi-x+i < hi-1 ↔ i < x-1 := by omega
  have hs : c-(hi-1)+(hi-x+i) = c-(x-1)+i := by omega
  simp only [nextOptionsFrom, opts, nextOptions, lowMask, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hi', hs]
  ac_rfl

private def tailRun : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, need, _ => need == 0
  | k+1, hi, F, need, bits =>
    let c := (k+1)*(hi-1)
    let g := minimumGap F c hi
    Nat.ble (need+1) (greedyScore (k+1) hi bits g) &&
      scan hi need (fun x => spacedSquares (k+1) x g) (fun x =>
        bif k == 0 then true else
          let options := nextOptionsFrom F c hi bits x
          let leftover := need-x*x
          Nat.ble (leftover+1) (greedyScore k x options g) &&
            (bif k == 1 then true else tailRun k x (extend F c (k*(x-1)) x) leftover options))
        160 bits

private theorem tailRun_complete {A : Finset ℕ} (hd : DistinctSums A)
    (hpositive : ∀ x ∈ A, 0 < x) (k hi F need : ℕ) (P R : Finset ℕ)
    (hdis : Disjoint P R) (hA : P ∪ R = A) (hF : FreeMask P (k*(hi-1)) F)
    (hcard : R.card = k) (hle : ∀ z ∈ R, z < hi) (hhi : hi ≤ 160) (hq : need ≤ sqSum R) :
    tailRun k hi F need (opts F (k*(hi-1)) hi) = true := by
  induction k generalizing hi F need P R with
  | zero =>
    have he := card_eq_zero.mp hcard
    simp [tailRun, show need = 0 by simpa [he,sqSum] using hq]
  | succ k ih =>
    have hP : P ⊆ A := hA ▸ subset_union_left
    have hR : R ⊆ A := hA ▸ subset_union_right
    have hn : R.Nonempty := card_pos.mp (by omega)
    let x := R.max' hn
    have hx : x ∈ R := max'_mem R hn
    have hxP : x ∉ P := fun hc => disjoint_left.mp hdis hc hx
    have hxi := hle x hx
    have hp := hpositive x (hR hx)
    have hcenter : hi-1 ≤ (k+1)*(hi-1) := by
      simpa using Nat.mul_le_mul_right (hi-1) (Nat.succ_le_succ (Nat.zero_le k))
    have hbits (z : ℕ) (hz : z ∈ R) :
        (opts F ((k+1)*(hi-1)) hi).testBit (hi-1-z) = true :=
      opts_bit (hpositive z (hR hz)) (hle z hz) hcenter
        (mask_allows hd (by have := hle z hz; omega) hP hF
          (fun h => disjoint_left.mp hdis h hz) (hR hz))
    let g := minimumGap F ((k+1)*(hi-1)) hi
    have hgap (y : ℕ) (hy : y ∈ R) (z : ℕ) (hz : z ∈ R) (hzy : z < y) : g ≤ y-z := by
      have hyi := hle y hy
      have hzpos := hpositive z (hR hz)
      have hdy : y-z ≤ hi-1 := by omega
      exact minimumGap_le hhi (by omega) (by omega)
        (mask_separation hd hzy (hdy.trans hcenter) hP hF
          (fun h => disjoint_left.mp hdis h hy) (fun h => disjoint_left.mp hdis h hz)
          (hR hy) (hR hz))
    have hc : sqSum R ≤ spacedSquares (k+1) x g :=
      sqSum_le_spaced (k+1) x g R hcard (fun y hy => le_max' R y hy) hgap
    have hgreedy : Nat.ble (need+1) (greedyScore (k+1) hi (opts F ((k+1)*(hi-1)) hi) g) = true :=
      Nat.ble_eq_true_of_le ((Nat.add_le_add_right hq 1).trans
        (greedyScore_bound (k+1) hi (opts F ((k+1)*(hi-1)) hi) g R hhi hcard hle hbits hgap))
    rw [tailRun]
    simp only [show minimumGap F ((k+1)*(hi-1)) hi = g from rfl, hgreedy, Bool.true_and]
    apply scan_complete (i := hi-1-x) (x := x) (spacedSquares_mono (k+1) g) hhi (by omega) (hq.trans hc) _
      160 _ (hbits x hx)
    by_cases hk : k = 0
    · simp [hk]
    · have hrest : (R.erase x).card = k := by rw [card_erase_of_mem hx, hcard]; omega
      have hlt (z : ℕ) (hz : z ∈ R.erase x) : z < x :=
        lt_of_le_of_ne (le_max' R z (mem_of_mem_erase hz)) (mem_erase.mp hz).1
      have hsum : sqSum (R.erase x) + x*x = sqSum R := by
        simpa only [sqSum,pow_two] using sum_erase_add R (fun z => z*z) hx
      have hd' : Disjoint (insert x P) (R.erase x) :=
        disjoint_insert_left.mpr ⟨notMem_erase _ _, hdis.mono_right (erase_subset _ _)⟩
      have hu : insert x P ∪ R.erase x = A := by
        rw [insert_union, union_comm P (R.erase x), ← insert_union, insert_erase hx,
          union_comm, hA]
      have hcap : k*(x-1)+x ≤ (k+1)*(hi-1) := by
        have hxx : x ≤ hi-1 := by omega
        calc
          _ ≤ k*(hi-1)+(hi-1) := Nat.add_le_add (Nat.mul_le_mul_left k (by omega)) hxx
          _ = _ := by rw [Nat.succ_mul]
      have hspan : x-1 ≤ k*(x-1) := by
        have hk' : 1 ≤ k := by omega
        simpa using Nat.mul_le_mul_right (x-1) hk'
      have hopt := (nextOptionsFrom_eq F ((k+1)*(hi-1)) hi x hxi.le hcenter hp).trans
        (nextOptions_eq F ((k+1)*(hi-1)) (k*(x-1)) x hp hspan hcap)
      have hnewF := extend_sound hF hcap hxP
      have hnewBits (z : ℕ) (hz : z ∈ R.erase x) :
          (nextOptionsFrom F ((k+1)*(hi-1)) hi (opts F ((k+1)*(hi-1)) hi) x).testBit (x-1-z) = true := by
        have hzR := mem_of_mem_erase hz
        have hzA := hR hzR
        rw [hopt]
        exact opts_bit (hpositive z hzA) (hlt z hz) hspan
          (mask_allows hd (by have := hlt z hz; omega)
            (insert_subset_iff.mpr ⟨hR hx,hP⟩) hnewF
            (fun h => disjoint_left.mp hd' h hz) hzA)
      have hneed : need-x*x ≤ sqSum (R.erase x) := by omega
      have hgreedy' :
          Nat.ble (need-x*x+1) (greedyScore k x
            (nextOptionsFrom F ((k+1)*(hi-1)) hi (opts F ((k+1)*(hi-1)) hi) x) g) = true :=
        Nat.ble_eq_true_of_le ((Nat.add_le_add_right hneed 1).trans
          (greedyScore_bound k x _ g (R.erase x) (hxi.le.trans hhi) hrest hlt hnewBits
            (fun y hy z hz => hgap y (mem_of_mem_erase hy) z (mem_of_mem_erase hz))))
      have hk0b : (k == 0) = false := by simpa using hk
      simp only [hk0b, Bool.cond_false, hgreedy', Bool.true_and]
      by_cases hk1 : k = 1
      · simp [hk1]
      · have hk1b : (k == 1) = false := by simpa using hk1
        rw [hk1b, Bool.cond_false, hopt]
        exact ih x (extend F ((k+1)*(hi-1)) (k*(x-1)) x) (need-x*x)
          (insert x P) (R.erase x) hd' hu hnewF hrest hlt (hxi.le.trans hhi) hneed

private def tailSearch (k hi F need : ℕ) : Bool :=
  tailRun k hi F need (opts F (k*(hi-1)) hi)

private theorem tailSearch_complete {A : Finset ℕ} (hd : DistinctSums A)
    (hpositive : ∀ x ∈ A, 0 < x) (k hi F need : ℕ) (P R : Finset ℕ)
    (hdis : Disjoint P R) (hA : P ∪ R = A) (hF : FreeMask P (k*(hi-1)) F)
    (hcard : R.card = k) (hle : ∀ z ∈ R, z < hi) (hhi : hi ≤ 160) (hq : need ≤ sqSum R) :
    tailSearch k hi F need = true :=
  tailRun_complete hd hpositive k hi F need P R hdis hA hF hcard hle hhi hq

private def tailCase (b c d : ℕ) : Bool :=
  (prefixMask [159,b,c] d).testBit 0 &&
    tailSearch 5 d (prefixMask [159,b,c,d] (5*(d-1))) (remainingSquares b c d)


private def tailRange (b c : ℕ) : Bool :=
  every (fun i => !tailCase b c (fourthFloor b c+i)) (c-fourthFloor b c)


private def tailOffset (b c start count : ℕ) : Bool :=
  every (fun i => !tailCase b c (fourthFloor b c+(start+i))) count

private theorem every_join {p : ℕ → Bool} {a b : ℕ}
    (ha : every p a = true) (hb : every (fun i => p (a+i)) b = true) :
    every p (a+b) = true := by
  induction b with
  | zero => exact ha
  | succ b ih =>
    rw [every, Bool.and_eq_true] at hb
    change every p (Nat.succ (a+b)) = true
    rw [every, Bool.and_eq_true]
    exact ⟨hb.1, ih hb.2⟩

private theorem tailOffset_join {b c a m n : ℕ}
    (h₁ : tailOffset b c a m = true) (h₂ : tailOffset b c (a+m) n = true) :
    tailOffset b c a (m+n) = true := by
  unfold tailOffset at *
  apply every_join h₁
  simpa only [Nat.add_assoc] using h₂

private theorem tailRange_eq (b c : ℕ) :
    tailRange b c = tailOffset b c 0 (c-fourthFloor b c) := by
  simp only [tailRange, tailOffset, Nat.zero_add]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_136_134 : tailOffset 150 136 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_137_134 : tailOffset 150 137 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_138_133 : tailOffset 150 138 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_139_133 : tailOffset 150 139 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_139_137 : tailOffset 150 139 4 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_140_133 : tailOffset 150 140 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_140_138 : tailOffset 150 140 5 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_141_134 : tailOffset 150 141 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_141_136 : tailOffset 150 141 2 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_141_138 : tailOffset 150 141 4 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_141_139 : tailOffset 150 141 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_141_140 : tailOffset 150 141 6 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_142_134 : tailOffset 150 142 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_142_138 : tailOffset 150 142 4 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_142_140 : tailOffset 150 142 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_142_141 : tailOffset 150 142 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_143_132 : tailOffset 150 143 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_143_137 : tailOffset 150 143 5 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_143_139 : tailOffset 150 143 7 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_143_141 : tailOffset 150 143 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_143_142 : tailOffset 150 143 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_144_132 : tailOffset 150 144 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_144_137 : tailOffset 150 144 5 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_144_139 : tailOffset 150 144 7 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_144_141 : tailOffset 150 144 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_144_142 : tailOffset 150 144 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_144_143 : tailOffset 150 144 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_132 : tailOffset 150 145 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_137 : tailOffset 150 145 5 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_139 : tailOffset 150 145 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_140 : tailOffset 150 145 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_141 : tailOffset 150 145 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_142 : tailOffset 150 145 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_143 : tailOffset 150 145 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_145_144 : tailOffset 150 145 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_128 : tailOffset 150 146 0 5 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_133 : tailOffset 150 146 5 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_136 : tailOffset 150 146 8 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_140 : tailOffset 150 146 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_141 : tailOffset 150 146 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_142 : tailOffset 150 146 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_143 : tailOffset 150 146 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_144 : tailOffset 150 146 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_146_145 : tailOffset 150 146 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_128 : tailOffset 150 147 0 6 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_134 : tailOffset 150 147 6 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_136 : tailOffset 150 147 8 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_139 : tailOffset 150 147 11 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_141 : tailOffset 150 147 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_142 : tailOffset 150 147 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_143 : tailOffset 150 147 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_144 : tailOffset 150 147 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_145 : tailOffset 150 147 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_147_146 : tailOffset 150 147 18 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_129 : tailOffset 150 148 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_134 : tailOffset 150 148 5 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_137 : tailOffset 150 148 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_138 : tailOffset 150 148 9 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_141 : tailOffset 150 148 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_142 : tailOffset 150 148 13 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_143 : tailOffset 150 148 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_144 : tailOffset 150 148 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_145 : tailOffset 150 148 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_146 : tailOffset 150 148 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_148_147 : tailOffset 150 148 18 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_129 : tailOffset 150 149 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_134 : tailOffset 150 149 5 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_137 : tailOffset 150 149 8 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_139 : tailOffset 150 149 10 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_141 : tailOffset 150 149 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_142 : tailOffset 150 149 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_143 : tailOffset 150 149 14 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_144 : tailOffset 150 149 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_145 : tailOffset 150 149 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_146 : tailOffset 150 149 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_147 : tailOffset 150 149 18 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_150_149_148 : tailOffset 150 149 19 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_136_134 : tailOffset 151 136 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_137_134 : tailOffset 151 137 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_138_133 : tailOffset 151 138 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_139_133 : tailOffset 151 139 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_139_137 : tailOffset 151 139 4 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_140_133 : tailOffset 151 140 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_140_137 : tailOffset 151 140 4 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_141_134 : tailOffset 151 141 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_141_137 : tailOffset 151 141 3 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_141_139 : tailOffset 151 141 5 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_142_134 : tailOffset 151 142 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_142_138 : tailOffset 151 142 4 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_142_140 : tailOffset 151 142 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_142_141 : tailOffset 151 142 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_132 : tailOffset 151 143 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_134 : tailOffset 151 143 2 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_136 : tailOffset 151 143 4 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_137 : tailOffset 151 143 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_138 : tailOffset 151 143 6 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_139 : tailOffset 151 143 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_140 : tailOffset 151 143 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_141 : tailOffset 151 143 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_143_142 : tailOffset 151 143 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_144_131 : tailOffset 151 144 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_144_135 : tailOffset 151 144 4 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_144_138 : tailOffset 151 144 7 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_144_140 : tailOffset 151 144 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_144_141 : tailOffset 151 144 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_144_142 : tailOffset 151 144 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_144_143 : tailOffset 151 144 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_131 : tailOffset 151 145 0 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_134 : tailOffset 151 145 3 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_138 : tailOffset 151 145 7 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_140 : tailOffset 151 145 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_141 : tailOffset 151 145 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_142 : tailOffset 151 145 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_143 : tailOffset 151 145 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_145_144 : tailOffset 151 145 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_127 : tailOffset 151 146 0 6 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_133 : tailOffset 151 146 6 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_136 : tailOffset 151 146 9 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_139 : tailOffset 151 146 12 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_141 : tailOffset 151 146 14 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_142 : tailOffset 151 146 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_143 : tailOffset 151 146 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_144 : tailOffset 151 146 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_146_145 : tailOffset 151 146 18 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_127 : tailOffset 151 147 0 6 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_133 : tailOffset 151 147 6 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_136 : tailOffset 151 147 9 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_140 : tailOffset 151 147 13 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_142 : tailOffset 151 147 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_143 : tailOffset 151 147 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_144 : tailOffset 151 147 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_145 : tailOffset 151 147 18 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_147_146 : tailOffset 151 147 19 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_127 : tailOffset 151 148 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_132 : tailOffset 151 148 5 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_136 : tailOffset 151 148 9 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_138 : tailOffset 151 148 11 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_141 : tailOffset 151 148 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_142 : tailOffset 151 148 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_143 : tailOffset 151 148 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_144 : tailOffset 151 148 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_145 : tailOffset 151 148 18 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_146 : tailOffset 151 148 19 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_148_147 : tailOffset 151 148 20 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_128 : tailOffset 151 149 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_133 : tailOffset 151 149 5 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_136 : tailOffset 151 149 8 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_138 : tailOffset 151 149 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_139 : tailOffset 151 149 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_140 : tailOffset 151 149 12 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_142 : tailOffset 151 149 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_143 : tailOffset 151 149 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_144 : tailOffset 151 149 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_145 : tailOffset 151 149 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_146 : tailOffset 151 149 18 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_147 : tailOffset 151 149 19 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_149_148 : tailOffset 151 149 20 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_128 : tailOffset 151 150 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_133 : tailOffset 151 150 5 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_136 : tailOffset 151 150 8 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_138 : tailOffset 151 150 10 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_140 : tailOffset 151 150 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_141 : tailOffset 151 150 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_142 : tailOffset 151 150 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_143 : tailOffset 151 150 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_144 : tailOffset 151 150 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_145 : tailOffset 151 150 17 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_146 : tailOffset 151 150 18 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_147 : tailOffset 151 150 19 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_148 : tailOffset 151 150 20 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_151_150_149 : tailOffset 151 150 21 1 = true := by decide +kernel

private theorem checkedFourth (b c : ℕ) (hb : 150 ≤ b) (hB : b ≤ 151)
    (hc : thirdFloor b ≤ c) (hC : c < b) :
    rankCheck 6 (fourthCut b c) (fourthFloor b c-1) [159,b,c] (fourthWindows b c) = true := by
  interval_cases b <;> norm_num [thirdFloor] at hc <;> interval_cases c
  · exact checkedFourth_150_136
  · exact checkedFourth_150_137
  · exact checkedFourth_150_138
  · exact checkedFourth_150_139
  · exact checkedFourth_150_140
  · exact checkedFourth_150_141
  · exact checkedFourth_150_142
  · exact checkedFourth_150_143
  · exact checkedFourth_150_144
  · exact checkedFourth_150_145
  · exact checkedFourth_150_146
  · exact checkedFourth_150_147
  · exact checkedFourth_150_148
  · exact checkedFourth_150_149
  · exact checkedFourth_151_136
  · exact checkedFourth_151_137
  · exact checkedFourth_151_138
  · exact checkedFourth_151_139
  · exact checkedFourth_151_140
  · exact checkedFourth_151_141
  · exact checkedFourth_151_142
  · exact checkedFourth_151_143
  · exact checkedFourth_151_144
  · exact checkedFourth_151_145
  · exact checkedFourth_151_146
  · exact checkedFourth_151_147
  · exact checkedFourth_151_148
  · exact checkedFourth_151_149
  · exact checkedFourth_151_150

private theorem packingChecked (b c x : ℕ) (hb : 150 ≤ b) (hB : b ≤ 151)
    (hc : thirdFloor b ≤ c) (hC : c < b) (hx : fourthFloor b c ≤ x) (hX : x < c) :
    packingCase b c x = true := by
  interval_cases b <;> norm_num [thirdFloor] at hc <;> interval_cases c
  · exact packingCert_150_136 x ((by decide +kernel : fourthFloor 150 136 = 134) ▸ hx) hX
  · exact packingCert_150_137 x ((by decide +kernel : fourthFloor 150 137 = 134) ▸ hx) hX
  · exact packingCert_150_138 x ((by decide +kernel : fourthFloor 150 138 = 133) ▸ hx) hX
  · exact packingCert_150_139 x ((by decide +kernel : fourthFloor 150 139 = 133) ▸ hx) hX
  · exact packingCert_150_140 x ((by decide +kernel : fourthFloor 150 140 = 133) ▸ hx) hX
  · exact packingCert_150_141 x ((by decide +kernel : fourthFloor 150 141 = 134) ▸ hx) hX
  · exact packingCert_150_142 x ((by decide +kernel : fourthFloor 150 142 = 134) ▸ hx) hX
  · exact packingCert_150_143 x ((by decide +kernel : fourthFloor 150 143 = 132) ▸ hx) hX
  · exact packingCert_150_144 x ((by decide +kernel : fourthFloor 150 144 = 132) ▸ hx) hX
  · exact packingCert_150_145 x ((by decide +kernel : fourthFloor 150 145 = 132) ▸ hx) hX
  · exact packingCert_150_146 x ((by decide +kernel : fourthFloor 150 146 = 128) ▸ hx) hX
  · exact packingCert_150_147 x ((by decide +kernel : fourthFloor 150 147 = 128) ▸ hx) hX
  · exact packingCert_150_148 x ((by decide +kernel : fourthFloor 150 148 = 129) ▸ hx) hX
  · exact packingCert_150_149 x ((by decide +kernel : fourthFloor 150 149 = 129) ▸ hx) hX
  · exact packingCert_151_136 x ((by decide +kernel : fourthFloor 151 136 = 134) ▸ hx) hX
  · exact packingCert_151_137 x ((by decide +kernel : fourthFloor 151 137 = 134) ▸ hx) hX
  · exact packingCert_151_138 x ((by decide +kernel : fourthFloor 151 138 = 133) ▸ hx) hX
  · exact packingCert_151_139 x ((by decide +kernel : fourthFloor 151 139 = 133) ▸ hx) hX
  · exact packingCert_151_140 x ((by decide +kernel : fourthFloor 151 140 = 133) ▸ hx) hX
  · exact packingCert_151_141 x ((by decide +kernel : fourthFloor 151 141 = 134) ▸ hx) hX
  · exact packingCert_151_142 x ((by decide +kernel : fourthFloor 151 142 = 134) ▸ hx) hX
  · exact packingCert_151_143 x ((by decide +kernel : fourthFloor 151 143 = 132) ▸ hx) hX
  · exact packingCert_151_144 x ((by decide +kernel : fourthFloor 151 144 = 131) ▸ hx) hX
  · exact packingCert_151_145 x ((by decide +kernel : fourthFloor 151 145 = 131) ▸ hx) hX
  · exact packingCert_151_146 x ((by decide +kernel : fourthFloor 151 146 = 127) ▸ hx) hX
  · exact packingCert_151_147 x ((by decide +kernel : fourthFloor 151 147 = 127) ▸ hx) hX
  · exact packingCert_151_148 x ((by decide +kernel : fourthFloor 151 148 = 127) ▸ hx) hX
  · exact packingCert_151_149 x ((by decide +kernel : fourthFloor 151 149 = 128) ▸ hx) hX
  · exact packingCert_151_150 x ((by decide +kernel : fourthFloor 151 150 = 128) ▸ hx) hX

private theorem noTail_150_136 : tailRange 150 136 = true := by
  have hn : 136-fourthFloor 150 136 = 2 := by decide +kernel
  exact ((tailRange_eq 150 136).trans (congrArg (tailOffset 150 136 0) hn)).trans tail_150_136_134


private theorem noTail_150_137 : tailRange 150 137 = true := by
  have hn : 137-fourthFloor 150 137 = 3 := by decide +kernel
  exact ((tailRange_eq 150 137).trans (congrArg (tailOffset 150 137 0) hn)).trans tail_150_137_134


private theorem noTail_150_138 : tailRange 150 138 = true := by
  have hn : 138-fourthFloor 150 138 = 5 := by decide +kernel
  exact ((tailRange_eq 150 138).trans (congrArg (tailOffset 150 138 0) hn)).trans tail_150_138_133


private theorem noTail_150_139 : tailRange 150 139 = true := by
  have hn : 139-fourthFloor 150 139 = 6 := by decide +kernel
  exact ((tailRange_eq 150 139).trans (congrArg (tailOffset 150 139 0) hn)).trans (@tailOffset_join 150 139 0 4 2 tail_150_139_133 tail_150_139_137)


private theorem noTail_150_140 : tailRange 150 140 = true := by
  have hn : 140-fourthFloor 150 140 = 7 := by decide +kernel
  exact ((tailRange_eq 150 140).trans (congrArg (tailOffset 150 140 0) hn)).trans (@tailOffset_join 150 140 0 5 2 tail_150_140_133 tail_150_140_138)


private theorem noTail_150_141 : tailRange 150 141 = true := by
  have hn : 141-fourthFloor 150 141 = 7 := by decide +kernel
  exact ((tailRange_eq 150 141).trans (congrArg (tailOffset 150 141 0) hn)).trans (@tailOffset_join 150 141 0 6 1 (@tailOffset_join 150 141 0 5 1 (@tailOffset_join 150 141 0 4 1 (@tailOffset_join 150 141 0 2 2 tail_150_141_134 tail_150_141_136) tail_150_141_138) tail_150_141_139) tail_150_141_140)


private theorem noTail_150_142 : tailRange 150 142 = true := by
  have hn : 142-fourthFloor 150 142 = 8 := by decide +kernel
  exact ((tailRange_eq 150 142).trans (congrArg (tailOffset 150 142 0) hn)).trans (@tailOffset_join 150 142 0 7 1 (@tailOffset_join 150 142 0 6 1 (@tailOffset_join 150 142 0 4 2 tail_150_142_134 tail_150_142_138) tail_150_142_140) tail_150_142_141)


private theorem noTail_150_143 : tailRange 150 143 = true := by
  have hn : 143-fourthFloor 150 143 = 11 := by decide +kernel
  exact ((tailRange_eq 150 143).trans (congrArg (tailOffset 150 143 0) hn)).trans (@tailOffset_join 150 143 0 10 1 (@tailOffset_join 150 143 0 9 1 (@tailOffset_join 150 143 0 7 2 (@tailOffset_join 150 143 0 5 2 tail_150_143_132 tail_150_143_137) tail_150_143_139) tail_150_143_141) tail_150_143_142)


private theorem noTail_150_144 : tailRange 150 144 = true := by
  have hn : 144-fourthFloor 150 144 = 12 := by decide +kernel
  exact ((tailRange_eq 150 144).trans (congrArg (tailOffset 150 144 0) hn)).trans (@tailOffset_join 150 144 0 11 1 (@tailOffset_join 150 144 0 10 1 (@tailOffset_join 150 144 0 9 1 (@tailOffset_join 150 144 0 7 2 (@tailOffset_join 150 144 0 5 2 tail_150_144_132 tail_150_144_137) tail_150_144_139) tail_150_144_141) tail_150_144_142) tail_150_144_143)


private theorem noTail_150_145 : tailRange 150 145 = true := by
  have hn : 145-fourthFloor 150 145 = 13 := by decide +kernel
  exact ((tailRange_eq 150 145).trans (congrArg (tailOffset 150 145 0) hn)).trans (@tailOffset_join 150 145 0 12 1 (@tailOffset_join 150 145 0 11 1 (@tailOffset_join 150 145 0 10 1 (@tailOffset_join 150 145 0 9 1 (@tailOffset_join 150 145 0 8 1 (@tailOffset_join 150 145 0 7 1 (@tailOffset_join 150 145 0 5 2 tail_150_145_132 tail_150_145_137) tail_150_145_139) tail_150_145_140) tail_150_145_141) tail_150_145_142) tail_150_145_143) tail_150_145_144)


private theorem noTail_150_146 : tailRange 150 146 = true := by
  have hn : 146-fourthFloor 150 146 = 18 := by decide +kernel
  exact ((tailRange_eq 150 146).trans (congrArg (tailOffset 150 146 0) hn)).trans (@tailOffset_join 150 146 0 17 1 (@tailOffset_join 150 146 0 16 1 (@tailOffset_join 150 146 0 15 1 (@tailOffset_join 150 146 0 14 1 (@tailOffset_join 150 146 0 13 1 (@tailOffset_join 150 146 0 12 1 (@tailOffset_join 150 146 0 8 4 (@tailOffset_join 150 146 0 5 3 tail_150_146_128 tail_150_146_133) tail_150_146_136) tail_150_146_140) tail_150_146_141) tail_150_146_142) tail_150_146_143) tail_150_146_144) tail_150_146_145)


private theorem noTail_150_147 : tailRange 150 147 = true := by
  have hn : 147-fourthFloor 150 147 = 19 := by decide +kernel
  exact ((tailRange_eq 150 147).trans (congrArg (tailOffset 150 147 0) hn)).trans (@tailOffset_join 150 147 0 18 1 (@tailOffset_join 150 147 0 17 1 (@tailOffset_join 150 147 0 16 1 (@tailOffset_join 150 147 0 15 1 (@tailOffset_join 150 147 0 14 1 (@tailOffset_join 150 147 0 13 1 (@tailOffset_join 150 147 0 11 2 (@tailOffset_join 150 147 0 8 3 (@tailOffset_join 150 147 0 6 2 tail_150_147_128 tail_150_147_134) tail_150_147_136) tail_150_147_139) tail_150_147_141) tail_150_147_142) tail_150_147_143) tail_150_147_144) tail_150_147_145) tail_150_147_146)


private theorem noTail_150_148 : tailRange 150 148 = true := by
  have hn : 148-fourthFloor 150 148 = 19 := by decide +kernel
  exact ((tailRange_eq 150 148).trans (congrArg (tailOffset 150 148 0) hn)).trans (@tailOffset_join 150 148 0 18 1 (@tailOffset_join 150 148 0 17 1 (@tailOffset_join 150 148 0 16 1 (@tailOffset_join 150 148 0 15 1 (@tailOffset_join 150 148 0 14 1 (@tailOffset_join 150 148 0 13 1 (@tailOffset_join 150 148 0 12 1 (@tailOffset_join 150 148 0 9 3 (@tailOffset_join 150 148 0 8 1 (@tailOffset_join 150 148 0 5 3 tail_150_148_129 tail_150_148_134) tail_150_148_137) tail_150_148_138) tail_150_148_141) tail_150_148_142) tail_150_148_143) tail_150_148_144) tail_150_148_145) tail_150_148_146) tail_150_148_147)


private theorem noTail_150_149 : tailRange 150 149 = true := by
  have hn : 149-fourthFloor 150 149 = 20 := by decide +kernel
  exact ((tailRange_eq 150 149).trans (congrArg (tailOffset 150 149 0) hn)).trans (@tailOffset_join 150 149 0 19 1 (@tailOffset_join 150 149 0 18 1 (@tailOffset_join 150 149 0 17 1 (@tailOffset_join 150 149 0 16 1 (@tailOffset_join 150 149 0 15 1 (@tailOffset_join 150 149 0 14 1 (@tailOffset_join 150 149 0 13 1 (@tailOffset_join 150 149 0 12 1 (@tailOffset_join 150 149 0 10 2 (@tailOffset_join 150 149 0 8 2 (@tailOffset_join 150 149 0 5 3 tail_150_149_129 tail_150_149_134) tail_150_149_137) tail_150_149_139) tail_150_149_141) tail_150_149_142) tail_150_149_143) tail_150_149_144) tail_150_149_145) tail_150_149_146) tail_150_149_147) tail_150_149_148)


private theorem noTail_151_136 : tailRange 151 136 = true := by
  have hn : 136-fourthFloor 151 136 = 2 := by decide +kernel
  exact ((tailRange_eq 151 136).trans (congrArg (tailOffset 151 136 0) hn)).trans tail_151_136_134


private theorem noTail_151_137 : tailRange 151 137 = true := by
  have hn : 137-fourthFloor 151 137 = 3 := by decide +kernel
  exact ((tailRange_eq 151 137).trans (congrArg (tailOffset 151 137 0) hn)).trans tail_151_137_134


private theorem noTail_151_138 : tailRange 151 138 = true := by
  have hn : 138-fourthFloor 151 138 = 5 := by decide +kernel
  exact ((tailRange_eq 151 138).trans (congrArg (tailOffset 151 138 0) hn)).trans tail_151_138_133


private theorem noTail_151_139 : tailRange 151 139 = true := by
  have hn : 139-fourthFloor 151 139 = 6 := by decide +kernel
  exact ((tailRange_eq 151 139).trans (congrArg (tailOffset 151 139 0) hn)).trans (@tailOffset_join 151 139 0 4 2 tail_151_139_133 tail_151_139_137)


private theorem noTail_151_140 : tailRange 151 140 = true := by
  have hn : 140-fourthFloor 151 140 = 7 := by decide +kernel
  exact ((tailRange_eq 151 140).trans (congrArg (tailOffset 151 140 0) hn)).trans (@tailOffset_join 151 140 0 4 3 tail_151_140_133 tail_151_140_137)


private theorem noTail_151_141 : tailRange 151 141 = true := by
  have hn : 141-fourthFloor 151 141 = 7 := by decide +kernel
  exact ((tailRange_eq 151 141).trans (congrArg (tailOffset 151 141 0) hn)).trans (@tailOffset_join 151 141 0 5 2 (@tailOffset_join 151 141 0 3 2 tail_151_141_134 tail_151_141_137) tail_151_141_139)


private theorem noTail_151_142 : tailRange 151 142 = true := by
  have hn : 142-fourthFloor 151 142 = 8 := by decide +kernel
  exact ((tailRange_eq 151 142).trans (congrArg (tailOffset 151 142 0) hn)).trans (@tailOffset_join 151 142 0 7 1 (@tailOffset_join 151 142 0 6 1 (@tailOffset_join 151 142 0 4 2 tail_151_142_134 tail_151_142_138) tail_151_142_140) tail_151_142_141)


private theorem noTail_151_143 : tailRange 151 143 = true := by
  have hn : 143-fourthFloor 151 143 = 11 := by decide +kernel
  exact ((tailRange_eq 151 143).trans (congrArg (tailOffset 151 143 0) hn)).trans (@tailOffset_join 151 143 0 10 1 (@tailOffset_join 151 143 0 9 1 (@tailOffset_join 151 143 0 8 1 (@tailOffset_join 151 143 0 7 1 (@tailOffset_join 151 143 0 6 1 (@tailOffset_join 151 143 0 5 1 (@tailOffset_join 151 143 0 4 1 (@tailOffset_join 151 143 0 2 2 tail_151_143_132 tail_151_143_134) tail_151_143_136) tail_151_143_137) tail_151_143_138) tail_151_143_139) tail_151_143_140) tail_151_143_141) tail_151_143_142)


private theorem noTail_151_144 : tailRange 151 144 = true := by
  have hn : 144-fourthFloor 151 144 = 13 := by decide +kernel
  exact ((tailRange_eq 151 144).trans (congrArg (tailOffset 151 144 0) hn)).trans (@tailOffset_join 151 144 0 12 1 (@tailOffset_join 151 144 0 11 1 (@tailOffset_join 151 144 0 10 1 (@tailOffset_join 151 144 0 9 1 (@tailOffset_join 151 144 0 7 2 (@tailOffset_join 151 144 0 4 3 tail_151_144_131 tail_151_144_135) tail_151_144_138) tail_151_144_140) tail_151_144_141) tail_151_144_142) tail_151_144_143)


private theorem noTail_151_145 : tailRange 151 145 = true := by
  have hn : 145-fourthFloor 151 145 = 14 := by decide +kernel
  exact ((tailRange_eq 151 145).trans (congrArg (tailOffset 151 145 0) hn)).trans (@tailOffset_join 151 145 0 13 1 (@tailOffset_join 151 145 0 12 1 (@tailOffset_join 151 145 0 11 1 (@tailOffset_join 151 145 0 10 1 (@tailOffset_join 151 145 0 9 1 (@tailOffset_join 151 145 0 7 2 (@tailOffset_join 151 145 0 3 4 tail_151_145_131 tail_151_145_134) tail_151_145_138) tail_151_145_140) tail_151_145_141) tail_151_145_142) tail_151_145_143) tail_151_145_144)


private theorem noTail_151_146 : tailRange 151 146 = true := by
  have hn : 146-fourthFloor 151 146 = 19 := by decide +kernel
  exact ((tailRange_eq 151 146).trans (congrArg (tailOffset 151 146 0) hn)).trans (@tailOffset_join 151 146 0 18 1 (@tailOffset_join 151 146 0 17 1 (@tailOffset_join 151 146 0 16 1 (@tailOffset_join 151 146 0 15 1 (@tailOffset_join 151 146 0 14 1 (@tailOffset_join 151 146 0 12 2 (@tailOffset_join 151 146 0 9 3 (@tailOffset_join 151 146 0 6 3 tail_151_146_127 tail_151_146_133) tail_151_146_136) tail_151_146_139) tail_151_146_141) tail_151_146_142) tail_151_146_143) tail_151_146_144) tail_151_146_145)


private theorem noTail_151_147 : tailRange 151 147 = true := by
  have hn : 147-fourthFloor 151 147 = 20 := by decide +kernel
  exact ((tailRange_eq 151 147).trans (congrArg (tailOffset 151 147 0) hn)).trans (@tailOffset_join 151 147 0 19 1 (@tailOffset_join 151 147 0 18 1 (@tailOffset_join 151 147 0 17 1 (@tailOffset_join 151 147 0 16 1 (@tailOffset_join 151 147 0 15 1 (@tailOffset_join 151 147 0 13 2 (@tailOffset_join 151 147 0 9 4 (@tailOffset_join 151 147 0 6 3 tail_151_147_127 tail_151_147_133) tail_151_147_136) tail_151_147_140) tail_151_147_142) tail_151_147_143) tail_151_147_144) tail_151_147_145) tail_151_147_146)


private theorem noTail_151_148 : tailRange 151 148 = true := by
  have hn : 148-fourthFloor 151 148 = 21 := by decide +kernel
  exact ((tailRange_eq 151 148).trans (congrArg (tailOffset 151 148 0) hn)).trans (@tailOffset_join 151 148 0 20 1 (@tailOffset_join 151 148 0 19 1 (@tailOffset_join 151 148 0 18 1 (@tailOffset_join 151 148 0 17 1 (@tailOffset_join 151 148 0 16 1 (@tailOffset_join 151 148 0 15 1 (@tailOffset_join 151 148 0 14 1 (@tailOffset_join 151 148 0 11 3 (@tailOffset_join 151 148 0 9 2 (@tailOffset_join 151 148 0 5 4 tail_151_148_127 tail_151_148_132) tail_151_148_136) tail_151_148_138) tail_151_148_141) tail_151_148_142) tail_151_148_143) tail_151_148_144) tail_151_148_145) tail_151_148_146) tail_151_148_147)


private theorem noTail_151_149 : tailRange 151 149 = true := by
  have hn : 149-fourthFloor 151 149 = 21 := by decide +kernel
  exact ((tailRange_eq 151 149).trans (congrArg (tailOffset 151 149 0) hn)).trans (@tailOffset_join 151 149 0 20 1 (@tailOffset_join 151 149 0 19 1 (@tailOffset_join 151 149 0 18 1 (@tailOffset_join 151 149 0 17 1 (@tailOffset_join 151 149 0 16 1 (@tailOffset_join 151 149 0 15 1 (@tailOffset_join 151 149 0 14 1 (@tailOffset_join 151 149 0 12 2 (@tailOffset_join 151 149 0 11 1 (@tailOffset_join 151 149 0 10 1 (@tailOffset_join 151 149 0 8 2 (@tailOffset_join 151 149 0 5 3 tail_151_149_128 tail_151_149_133) tail_151_149_136) tail_151_149_138) tail_151_149_139) tail_151_149_140) tail_151_149_142) tail_151_149_143) tail_151_149_144) tail_151_149_145) tail_151_149_146) tail_151_149_147) tail_151_149_148)


private theorem noTail_151_150 : tailRange 151 150 = true := by
  have hn : 150-fourthFloor 151 150 = 22 := by decide +kernel
  exact ((tailRange_eq 151 150).trans (congrArg (tailOffset 151 150 0) hn)).trans (@tailOffset_join 151 150 0 21 1 (@tailOffset_join 151 150 0 20 1 (@tailOffset_join 151 150 0 19 1 (@tailOffset_join 151 150 0 18 1 (@tailOffset_join 151 150 0 17 1 (@tailOffset_join 151 150 0 16 1 (@tailOffset_join 151 150 0 15 1 (@tailOffset_join 151 150 0 14 1 (@tailOffset_join 151 150 0 13 1 (@tailOffset_join 151 150 0 12 1 (@tailOffset_join 151 150 0 10 2 (@tailOffset_join 151 150 0 8 2 (@tailOffset_join 151 150 0 5 3 tail_151_150_128 tail_151_150_133) tail_151_150_136) tail_151_150_138) tail_151_150_140) tail_151_150_141) tail_151_150_142) tail_151_150_143) tail_151_150_144) tail_151_150_145) tail_151_150_146) tail_151_150_147) tail_151_150_148) tail_151_150_149)


private theorem tailChecked (b c x : ℕ) (hb : 150 ≤ b) (hB : b ≤ 151)
    (hc : thirdFloor b ≤ c) (hC : c < b) (hx : fourthFloor b c ≤ x) (hX : x < c) :
    tailCase b c x = false := by
  have h : tailRange b c = true := by
    interval_cases b <;> norm_num [thirdFloor] at hc <;> interval_cases c
    · exact noTail_150_136
    · exact noTail_150_137
    · exact noTail_150_138
    · exact noTail_150_139
    · exact noTail_150_140
    · exact noTail_150_141
    · exact noTail_150_142
    · exact noTail_150_143
    · exact noTail_150_144
    · exact noTail_150_145
    · exact noTail_150_146
    · exact noTail_150_147
    · exact noTail_150_148
    · exact noTail_150_149
    · exact noTail_151_136
    · exact noTail_151_137
    · exact noTail_151_138
    · exact noTail_151_139
    · exact noTail_151_140
    · exact noTail_151_141
    · exact noTail_151_142
    · exact noTail_151_143
    · exact noTail_151_144
    · exact noTail_151_145
    · exact noTail_151_146
    · exact noTail_151_147
    · exact noTail_151_148
    · exact noTail_151_149
    · exact noTail_151_150
  have ht := every_spec h (i := x-fourthFloor b c) (by omega)
  have he : (!tailCase b c x) = true := by
    simpa only [show fourthFloor b c + (x-fourthFloor b c) = x by omega] using ht
  cases hcase : tailCase b c x <;> simp_all

private theorem append_partition {xs : List ℕ} {R A : Finset ℕ} {x : ℕ}
    (hd : Disjoint xs.toFinset R) (hp : xs.toFinset ∪ R = A) (hx : x ∈ R) :
    Disjoint (xs++[x]).toFinset (R.erase x) ∧ (xs++[x]).toFinset ∪ R.erase x = A := by
  simp only [List.toFinset_append, List.toFinset_cons,List.toFinset_nil, insert_empty_eq]
  refine ⟨disjoint_union_left.mpr ⟨hd.mono_right (erase_subset _ _), ?_⟩, ?_⟩
  · exact disjoint_singleton_left.mpr (notMem_erase _ _)
  · rwa [union_assoc, singleton_union, insert_erase hx]

private theorem erase_data (R : Finset ℕ) {x : ℕ} (hx : x ∈ R) (hmax : ∀ y ∈ R, y ≤ x) :
    (R.erase x).card+1 = R.card ∧ ∀ y ∈ R.erase x, y < x := by
  refine ⟨card_erase_add_one hx, fun y hy => ?_⟩
  exact lt_of_le_of_ne (hmax y (mem_of_mem_erase hy)) (mem_erase.mp hy).1

set_option maxHeartbeats 1500000 in
private theorem impossible {A : Finset ℕ} (hA : A ⊆ Icc 1 159) (h159 : 159 ∈ A)
    (hex : ∃ y ∈ A.erase 159, 150 ≤ y) (hlim : ∀ y ∈ A.erase 159, y ≤ 151) (hcard : A.card = 9) (_hsq : 87381 ≤ sqSum A)
    (hd : DistinctSums A) : False := by
  let U := A.erase 159
  have hUcard : U.card = 8 := by
    rw [show U = A.erase 159 from rfl, card_erase_of_mem h159, hcard]
  have hU : U.Nonempty := card_pos.mp (by omega)
  let b := U.max' hU
  have hb : b ∈ U := max'_mem U hU
  have hb151 : b ≤ 151 := hlim b hb
  obtain ⟨y,hy,hy150⟩ := hex
  have hUb (x : ℕ) (hx : x ∈ U) : x ≤ b := le_max' U x hx
  have part₁ : Disjoint ([159] : List ℕ).toFinset U ∧ ([159] : List ℕ).toFinset ∪ U = A := by
    have hpart : Disjoint ({159} : Finset ℕ) (A.erase 159) ∧
        ({159} : Finset ℕ) ∪ A.erase 159 = A :=
      ⟨disjoint_singleton_left.mpr (notMem_erase _ _), by rw [singleton_union, insert_erase h159]⟩
    simpa only [U, List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using hpart
  have hb150 : 150 ≤ b := hy150.trans (hUb y hy)
  let V := U.erase b
  have hVdata := erase_data U hb hUb
  have hVcard : V.card = 7 := by
    have hh : V.card+1 = U.card := hVdata.1
    omega
  have hV : V.Nonempty := card_pos.mp (by omega)
  let c := V.max' hV
  have hc : c ∈ V := max'_mem V hV
  have hcLt : c < b := hVdata.2 c hc
  have hVc (x : ℕ) (hx : x ∈ V) : x ≤ c := le_max' V x hx
  have part₂ : Disjoint [159,b].toFinset V ∧ [159,b].toFinset ∪ V = A :=
    append_partition (xs := [159]) part₁.1 part₁.2 hb
  have hb159 : b ≠ 159 := by omega
  have nd₂ : [159,b].Nodup := by simp [Ne.symm hb159]
  have hcFloor : thirdFloor b ≤ c := by
    by_contra h
    exact rankCheck_sound hd [159,b] (thirdWindows b) nd₂ part₂.1 part₂.2 7 (thirdCut b)
      (thirdFloor b-1) hVcard (by decide) (by simpa [hcard] using thirdCut_le b)
      (checkedThird b hb150 hb151) (fun z hz => by have := hVc z hz; omega)
  let W := V.erase c
  have hWdata := erase_data V hc hVc
  have hWcard : W.card = 6 := by have hh : W.card+1 = V.card := hWdata.1; omega
  have hW : W.Nonempty := card_pos.mp (by omega)
  let d := W.max' hW
  have hdW : d ∈ W := max'_mem W hW
  have hdLt : d < c := hWdata.2 d hdW
  have hWd (x : ℕ) (hx : x ∈ W) : x ≤ d := le_max' W x hx
  have part₃ : Disjoint [159,b,c].toFinset W ∧ [159,b,c].toFinset ∪ W = A :=
    append_partition (xs := [159,b]) part₂.1 part₂.2 hc
  have nd₃ : [159,b,c].Nodup := by
    have h1 : 159 ≠ b := by omega
    have h2 : 159 ≠ c := by omega
    have h3 : b ≠ c := by omega
    simp [h1,h2,h3]
  have hdFloor : fourthFloor b c ≤ d := by
    by_contra h
    exact rankCheck_sound hd [159,b,c] (fourthWindows b c) nd₃ part₃.1 part₃.2
      6 (fourthCut b c) (fourthFloor b c-1) hWcard (by decide)
      (by rw [hcard]; exact fourthCut_le b c)
      (checkedFourth b c hb150 hb151 hcFloor hcLt) (fun z hz => by have := hWd z hz; omega)
  let R := W.erase d
  have hRdata := erase_data W hdW hWd
  have hRcard : R.card = 5 := by have hh : R.card+1 = W.card := hRdata.1; omega
  let P := [159,b,c,d].toFinset
  let P₃ := [159,b,c].toFinset
  have part₄ : Disjoint P R ∧ P ∪ R = A :=
    append_partition (xs := [159,b,c]) part₃.1 part₃.2 hdW
  have hpos (x : ℕ) (hx : x ∈ A) : 0 < x := (mem_Icc.mp (hA hx)).1
  have hdP : d ∉ P₃ := fun h => disjoint_left.mp part₃.1 h hdW
  have hdA : d ∈ A := (show W ⊆ A from part₃.2 ▸ subset_union_right) hdW
  have hP₃ : P₃ ⊆ A := part₃.2 ▸ subset_union_left
  have hbit : (prefixMask [159,b,c] d).testBit 0 = true := by
    simpa using mask_allows hd (le_refl d) hP₃ (prefixMask_sound _ nd₃ d) hdP hdA
  have hanb : 159 ≠ b := by omega
  have hanc : 159 ≠ c := by omega
  have hand : 159 ≠ d := by omega
  have hbnc : b ≠ c := by omega
  have hbnd : b ≠ d := by omega
  have hcnd : c ≠ d := by omega
  have nd₄ : [159,b,c,d].Nodup := by simp [hanb,hanc,hand,hbnc,hbnd,hcnd]
  have hneed := packingNeed_sound b c d hd nd₄ part₄.1 part₄.2 hRcard
    (packingChecked b c d hb150 hb151 hcFloor hcLt hdFloor hdLt)
  have hhit := tailSearch_complete hd hpos 5 d (prefixMask [159,b,c,d] (5*(d-1)))
    (remainingSquares b c d) P R part₄.1 part₄.2 (prefixMask_sound _ nd₄ _) hRcard
    hRdata.2 (by omega) hneed
  have actual : tailCase b c d = true := by simp [tailCase, hbit, hhit]
  have hno := tailChecked b c d hb150 hb151 hcFloor hcLt hdFloor hdLt
  exact Bool.noConfusion (actual.symm.trans hno)

end ErdosOne159_150_151

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro A hA h159 hex hlim hcard hsq _ _
  by_contra h
  apply ErdosOne159_150_151.impossible hA h159 hex hlim hcard hsq
  intro S hS T hT hST
  by_contra hne
  exact h ⟨S,hS,T,hT,hne,hST⟩
