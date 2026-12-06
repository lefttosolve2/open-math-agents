import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @poyih

/- The rank-growth recurrence is the one used in @alanglinais7's Erdős 1
   certificate (PR #157863). The interval search below uses the exact offsets
   of the already fixed largest elements to constrain the residual ranks. -/
namespace ErdosOne159_148_149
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


private def thirdFloor (b : ℕ) : ℕ := if b = 148 then 135 else 133
private def thirdCut (b : ℕ) : ℕ := if b = 148 then 185 else 172
private def thirdWindows : ℕ → List ℕ
  | 148 => [148, 134, 159]
  | 149 => [132, 159, 149]
  | _ => []
private def fourthData (b c : ℕ) : ℕ :=
  (if b = 148 then 0x83b583b686c186bf86c187ba87b887ba87ba88b989bd88bd87b9 else 0x82b682b781b486c186c186c286bb86b686be85bf86bc86bc86bc87bd86bd85c2) >>> (16*(c-thirdFloor b))
private def fourthFloor (b c : ℕ) : ℕ := (fourthData b c >>> 8) % 256
private def fourthCut (b c : ℕ) : ℕ := fourthData b c % 256
private def fourthWindows : ℕ → ℕ → List ℕ
  | 148, 135 => [148, 159, 135]
  | 148, 136 => [148, 159, 136]
  | 148, 137 => [148, 159, 137]
  | 148, 138 => [148, 159, 138, 135]
  | 148, 139 => [148, 159, 134]
  | 148, 140 => [148, 159, 140, 134]
  | 148, 141 => [148, 159, 141, 134]
  | 148, 142 => [148, 159, 142, 134]
  | 148, 143 => [148, 159, 143, 133]
  | 148, 144 => [148, 159, 144, 133]
  | 148, 145 => [148, 159, 133, 145]
  | 148, 146 => [148, 159, 130]
  | 148, 147 => [148, 159, 130]
  | 149, 133 => [159, 149, 133]
  | 149, 134 => [149, 159, 134]
  | 149, 135 => [149, 159, 135]
  | 149, 136 => [149, 159, 136, 133]
  | 149, 137 => [149, 159, 133]
  | 149, 138 => [149, 159, 138, 133]
  | 149, 139 => [149, 159, 139, 132]
  | 149, 140 => [149, 159, 140, 133]
  | 149, 141 => [151, 141, 159, 133, 149]
  | 149, 142 => [149, 142, 159, 133]
  | 149, 143 => [149, 159, 143, 133]
  | 149, 144 => [149, 159, 144, 133]
  | 149, 145 => [149, 159, 133, 145]
  | 149, 146 => [149, 159, 128]
  | 149, 147 => [149, 159, 129]
  | 149, 148 => [149, 129, 159]
  | _, _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_135 :
    rankCheck 6 (fourthCut 148 135) (fourthFloor 148 135-1) [159,148,135]
      (fourthWindows 148 135) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_136 :
    rankCheck 6 (fourthCut 148 136) (fourthFloor 148 136-1) [159,148,136]
      (fourthWindows 148 136) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_137 :
    rankCheck 6 (fourthCut 148 137) (fourthFloor 148 137-1) [159,148,137]
      (fourthWindows 148 137) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_138 :
    rankCheck 6 (fourthCut 148 138) (fourthFloor 148 138-1) [159,148,138]
      (fourthWindows 148 138) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_139 :
    rankCheck 6 (fourthCut 148 139) (fourthFloor 148 139-1) [159,148,139]
      (fourthWindows 148 139) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_140 :
    rankCheck 6 (fourthCut 148 140) (fourthFloor 148 140-1) [159,148,140]
      (fourthWindows 148 140) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_141 :
    rankCheck 6 (fourthCut 148 141) (fourthFloor 148 141-1) [159,148,141]
      (fourthWindows 148 141) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_142 :
    rankCheck 6 (fourthCut 148 142) (fourthFloor 148 142-1) [159,148,142]
      (fourthWindows 148 142) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_143 :
    rankCheck 6 (fourthCut 148 143) (fourthFloor 148 143-1) [159,148,143]
      (fourthWindows 148 143) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_144 :
    rankCheck 6 (fourthCut 148 144) (fourthFloor 148 144-1) [159,148,144]
      (fourthWindows 148 144) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_145 :
    rankCheck 6 (fourthCut 148 145) (fourthFloor 148 145-1) [159,148,145]
      (fourthWindows 148 145) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_146 :
    rankCheck 6 (fourthCut 148 146) (fourthFloor 148 146-1) [159,148,146]
      (fourthWindows 148 146) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_148_147 :
    rankCheck 6 (fourthCut 148 147) (fourthFloor 148 147-1) [159,148,147]
      (fourthWindows 148 147) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_133 :
    rankCheck 6 (fourthCut 149 133) (fourthFloor 149 133-1) [159,149,133]
      (fourthWindows 149 133) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_134 :
    rankCheck 6 (fourthCut 149 134) (fourthFloor 149 134-1) [159,149,134]
      (fourthWindows 149 134) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_135 :
    rankCheck 6 (fourthCut 149 135) (fourthFloor 149 135-1) [159,149,135]
      (fourthWindows 149 135) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_136 :
    rankCheck 6 (fourthCut 149 136) (fourthFloor 149 136-1) [159,149,136]
      (fourthWindows 149 136) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_137 :
    rankCheck 6 (fourthCut 149 137) (fourthFloor 149 137-1) [159,149,137]
      (fourthWindows 149 137) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_138 :
    rankCheck 6 (fourthCut 149 138) (fourthFloor 149 138-1) [159,149,138]
      (fourthWindows 149 138) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_139 :
    rankCheck 6 (fourthCut 149 139) (fourthFloor 149 139-1) [159,149,139]
      (fourthWindows 149 139) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_140 :
    rankCheck 6 (fourthCut 149 140) (fourthFloor 149 140-1) [159,149,140]
      (fourthWindows 149 140) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_141 :
    rankCheck 6 (fourthCut 149 141) (fourthFloor 149 141-1) [159,149,141]
      (fourthWindows 149 141) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_142 :
    rankCheck 6 (fourthCut 149 142) (fourthFloor 149 142-1) [159,149,142]
      (fourthWindows 149 142) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_143 :
    rankCheck 6 (fourthCut 149 143) (fourthFloor 149 143-1) [159,149,143]
      (fourthWindows 149 143) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_144 :
    rankCheck 6 (fourthCut 149 144) (fourthFloor 149 144-1) [159,149,144]
      (fourthWindows 149 144) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_145 :
    rankCheck 6 (fourthCut 149 145) (fourthFloor 149 145-1) [159,149,145]
      (fourthWindows 149 145) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_146 :
    rankCheck 6 (fourthCut 149 146) (fourthFloor 149 146-1) [159,149,146]
      (fourthWindows 149 146) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_147 :
    rankCheck 6 (fourthCut 149 147) (fourthFloor 149 147-1) [159,149,147]
      (fourthWindows 149 147) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFourth_149_148 :
    rankCheck 6 (fourthCut 149 148) (fourthFloor 149 148-1) [159,149,148]
      (fourthWindows 149 148) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedThird (b : ℕ) (hb : 148 ≤ b) (hB : b ≤ 149) :
    rankCheck 7 (thirdCut b) (thirdFloor b-1) [159,b] (thirdWindows b) = true := by
  interval_cases b <;> decide +kernel

private theorem checkedFourth (b c : ℕ) (hb : 148 ≤ b) (hB : b ≤ 149)
    (hc : thirdFloor b ≤ c) (hC : c < b) :
    rankCheck 6 (fourthCut b c) (fourthFloor b c-1) [159,b,c] (fourthWindows b c) = true := by
  interval_cases b <;> norm_num [thirdFloor] at hc <;> interval_cases c
  · exact checkedFourth_148_135
  · exact checkedFourth_148_136
  · exact checkedFourth_148_137
  · exact checkedFourth_148_138
  · exact checkedFourth_148_139
  · exact checkedFourth_148_140
  · exact checkedFourth_148_141
  · exact checkedFourth_148_142
  · exact checkedFourth_148_143
  · exact checkedFourth_148_144
  · exact checkedFourth_148_145
  · exact checkedFourth_148_146
  · exact checkedFourth_148_147
  · exact checkedFourth_149_133
  · exact checkedFourth_149_134
  · exact checkedFourth_149_135
  · exact checkedFourth_149_136
  · exact checkedFourth_149_137
  · exact checkedFourth_149_138
  · exact checkedFourth_149_139
  · exact checkedFourth_149_140
  · exact checkedFourth_149_141
  · exact checkedFourth_149_142
  · exact checkedFourth_149_143
  · exact checkedFourth_149_144
  · exact checkedFourth_149_145
  · exact checkedFourth_149_146
  · exact checkedFourth_149_147
  · exact checkedFourth_149_148

private theorem thirdCut_le (b : ℕ) : thirdCut b ≤ 512 := by
  unfold thirdCut
  split <;> decide

private theorem fourthCut_le (b c : ℕ) : fourthCut b c ≤ 512 :=
  (Nat.mod_lt _ (by decide : 0 < 256)).le.trans (by decide)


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

private def packingValue (center table : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j ∧ j ≤ center then packingWeight center table j.toNat else 0

private def packingPenalty (L i : ℕ) : ℕ := (2*max (i-L) (L-i)-1)^2

private def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumUpTo f i + f i

private theorem sumUpTo_eq (f : ℕ → ℕ) (n : ℕ) :
    sumUpTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => simp [sumUpTo, sum_range_succ, ih]

private def packingTotal (center table : ℕ) : ℕ :=
  sumUpTo (packingWeight center table) (center+1)

private def packingCheck (xs : List ℕ) (k L level table need : ℕ) : Bool :=
  let center := 2*L+xs.sum
  Nat.ble level ((2*L+1)^2) &&
    Nat.ble (2^k*need+packingTotal center table) (2^k*level) &&
    every (fun i => Nat.ble level
      (packingPenalty L i+((offsets xs).map (fun j => packingWeight center table (i+j))).sum))
      (L+1)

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

private theorem offsets_le_sum (xs : List ℕ) {i : ℕ} (hi : i ∈ offsets xs) : i ≤ xs.sum := by
  induction xs generalizing i with
  | nil => simpa [offsets] using hi
  | cons a xs ih =>
    rw [offsets, List.mem_append] at hi
    rcases hi with hi | hi
    · have h := ih hi
      simp only [List.sum_cons]
      omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact Nat.add_le_add_left (ih hj) a

private theorem offsets_reflect (xs : List ℕ) (f : ℕ → ℕ) :
    ((offsets xs).map (fun i => f (xs.sum-i))).sum = ((offsets xs).map f).sum := by
  induction xs generalizing f with
  | nil => simp [offsets]
  | cons a xs ih =>
    simp only [offsets, List.sum_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, Nat.add_sub_add_left]
    have he :
        (offsets xs).map (fun i => f (a+xs.sum-i)) =
          (offsets xs).map (fun i => f (a+(xs.sum-i))) := by
      apply List.map_congr_left
      intro i hi
      have h := offsets_le_sum xs hi
      congr 1
      omega
    rw [he, ih (fun i => f (a+i)), ih f, Nat.add_comm]

private theorem packing_row_reflect (xs : List ℕ) (L table i : ℕ) (hi : i ≤ 2*L) :
    packingPenalty L i +
        ((offsets xs).map (fun j => packingWeight (2*L+xs.sum) table (i+j))).sum =
      packingPenalty L (2*L-i) +
        ((offsets xs).map (fun j => packingWeight (2*L+xs.sum) table (2*L-i+j))).sum := by
  have hcost : packingPenalty L i = packingPenalty L (2*L-i) := by
    have h₁ : i-L = L-(2*L-i) := by omega
    have h₂ : L-i = 2*L-i-L := by omega
    unfold packingPenalty
    rw [h₁, h₂, max_comm]
  rw [hcost]
  congr 1
  calc
    _ = ((offsets xs).map (fun j => packingWeight (2*L+xs.sum) table
        (2*L-i+(xs.sum-j)))).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := offsets_le_sum xs hj
      have h₁ : 2*(i+j)-(2*L+xs.sum) = 2*L+xs.sum-2*(2*L-i+(xs.sum-j)) := by omega
      have h₂ : 2*L+xs.sum-2*(i+j) = 2*(2*L-i+(xs.sum-j))-(2*L+xs.sum) := by omega
      unfold packingWeight
      rw [h₁,h₂,max_comm]
    _ = _ := offsets_reflect xs (fun j => packingWeight (2*L+xs.sum) table (2*L-i+j))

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

private theorem packing_sound {xs : List ℕ} {A R : Finset ℕ} {k L level table need : ℕ}
    (hn : xs.Nodup) (hdis : Disjoint xs.toFinset R) (hA : xs.toFinset ∪ R = A)
    (hd : DistinctSums A) (hR : R.card = k) (cert : packingCheck xs k L level table need = true) :
    need ≤ sqSum R := by
  let P := xs.toFinset
  let C := 2*L+xs.sum
  let a : ℕ := (R.sum id)/2
  let p : ℕ := (R.sum id)%2
  let V (S : Finset ℕ) : ℤ := (S.sum id : ℕ) + (L : ℤ) - a
  let W := packingValue C table
  have hP : P.sum id = xs.sum := list_toFinset_sum xs hn
  have hp : p ≤ 1 := by dsimp [p]; omega
  have ha : R.sum id = 2*a+p := by dsimp [a,p]; omega
  have hcert : (level ≤ (2*L+1)^2 ∧ 2^k*need+packingTotal C table ≤ 2^k*level) ∧
      every (fun i => Nat.ble level
        (packingPenalty L i+((offsets xs).map (fun j => packingWeight C table (i+j))).sum))
        (L+1) = true := by
    simpa only [packingCheck, C, Bool.and_eq_true, Nat.ble_eq] using cert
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
      have ht : level ≤ packingPenalty L i +
          ((offsets xs).map (fun j => packingWeight C table (i+j))).sum := by
        by_cases hil : i ≤ L
        · exact Nat.ble_eq.mp (every_spec hcert.2 (i := i) (by omega))
        · rw [show packingPenalty L i +
              ((offsets xs).map (fun j => packingWeight C table (i+j))).sum =
                packingPenalty L (2*L-i) +
                ((offsets xs).map (fun j => packingWeight C table (2*L-i+j))).sum
                from packing_row_reflect xs L table i hile]
          exact Nat.ble_eq.mp (every_spec hcert.2 (i := 2*L-i) (by omega))
      rw [offsets_weight xs hn] at ht
      change level ≤ (2*d-1)^2 + ∑ T ∈ P.powerset, packingWeight C table (i+T.sum id) at ht
      have hvalue (T : Finset ℕ) (hT : T ∈ P.powerset) :
          W ((T.sum id : ℕ) + V S) = packingWeight C table (i+T.sum id) := by
        have hle : T.sum id ≤ xs.sum :=
          (sum_le_sum_of_subset (mem_powerset.mp hT)).trans (le_of_eq hP)
        have hr : ((i + T.sum id : ℕ) : ℤ) = (T.sum id : ℕ) + V S := by
          push_cast
          rw [hi, add_comm]
        have hpos : (0 : ℤ) ≤ (T.sum id : ℕ) + V S := by omega
        have htop : (T.sum id : ℕ) + V S ≤ (C : ℤ) := by dsimp [C]; omega
        have hz : 0 ≤ (T.sum id : ℕ) + V S ∧ (T.sum id : ℕ) + V S ≤ (C : ℤ) := ⟨hpos,htop⟩
        simp only [W, packingValue, if_pos hz]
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
      have hcap : (level : ℝ) ≤ (((2*L+1 : ℕ) : ℝ))^2 := by exact_mod_cast hcert.1.1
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
        (packingTotal C table : ℝ) := by
    rw [sum_comm, ← sum_product (f := fun ST : Finset ℕ × Finset ℕ => (W (key ST) : ℝ))]
    change (∑ ST ∈ P.powerset ×ˢ R.powerset, (W (key ST) : ℝ)) ≤ _
    have ht (ST : Finset ℕ × Finset ℕ) :
        (W (key ST) : ℝ) = if 0 ≤ key ST ∧ key ST ≤ C then
          (packingWeight C table (key ST).toNat : ℝ) else 0 := by
      unfold W packingValue
      split <;> simp
    simp_rw [ht]
    rw [← sum_filter]
    change (∑ ST ∈ D, (packingWeight C table (key ST).toNat : ℝ)) ≤ _
    have himage :
        (∑ i ∈ D.image (fun ST => (key ST).toNat), (packingWeight C table i : ℝ)) =
          ∑ ST ∈ D, (packingWeight C table (key ST).toNat : ℝ) :=
      sum_image (f := fun i => (packingWeight C table i : ℝ)) hinj
    rw [← himage]
    have hsub : D.image (fun ST => (key ST).toNat) ⊆ range (C+1) := by
      intro z hz
      obtain ⟨ST,hST,rfl⟩ := mem_image.mp hz
      have hST' : key ST ≤ (C : ℤ) := (mem_filter.mp hST).2.2
      exact mem_range.mpr (by omega)
    have hle := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => (packingWeight C table i : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    have he : (∑ i ∈ range (C+1), (packingWeight C table i : ℝ)) =
        (packingTotal C table : ℝ) := by
      rw [packingTotal, sumUpTo_eq, Nat.cast_sum]
    exact hle.trans (le_of_eq he)
  have hsum := sum_le_sum hrow
  rw [sum_const, card_powerset, nsmul_eq_mul, sum_add_distrib, dev_sq_sum, hR] at hsum
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hnum :
      (2:ℝ)^k*(need:ℝ)+(packingTotal C table:ℝ) ≤ (2:ℝ)^k*(level:ℝ) := by
    exact_mod_cast hcert.1.2
  have hfinal : (2:ℝ)^k*(need:ℝ) ≤ (2:ℝ)^k*(sqSum R:ℝ) := by linarith only [hsum, hW, hnum]
  exact_mod_cast (le_of_mul_le_mul_left hfinal (by positivity : (0:ℝ) < 2^k))


private def packingRow : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 148, 135 => []
  | 148, 136 => []
  | 148, 137 => []
  | 148, 138 => [ (298914, 0xc005000c402c013004d010c06501e007d01fc08b01c808602b40b903440ee03f010a049c14c05c819607541fc085c23909982800a2c29b0ac42c70ae02be0b402c60b102c80aec2b50af82bd0a8c2920a0025b09302570958249093424608fc25409782630a2029a0a3c2980ad42cb0b903070ca03500de438c0e783c70fa83fc1038418109843e10f443d116c469117c45c11b846c118045510d042410b04120ffc41410403e20f683e80fb03f20fc03dc0f683ea0f943ea103843010f844e11b849d133c4df13a451e151854d159858d16c45ca17945ea186863c18fc63c194c663192064b19c866c1928654191465c196c63e18bc661, 50086),
    (298992, 0x2c01ac03700bc04a0170051018c06701f407f01ec0b902340a6027c0b203080ea03f40fa03cc11c055c17006381a50798204085422c09ac27709fc2770a782a80adc2ae0a682af0a982be0ad82ab0aa029e0a5c28009e827309b425c097025a096426d09d826e09d828e0a5c2aa0aa42cd0b8c2e60c383270cf43590e043980ee03b50f903f810343ee107442f10f442810fc4401160433112c45f112443d10a042e1074413105c40e0fdc401102040c0ff4403100c4020fbc41c106842d106c43b1184487120c4a6134c4f913dc52914bc56815d4581166c5c917905ee182460818f864218e463d190864e194464c18ec62017ec651191463718e8650, 49774) ]
  | 148, 139 => [ (296948, 0x3401900a803200c8032010c04a013005a017806e01cc08502640a203240ef041c130055017606901c4078820c089024a09c427c0a402ab0af82d00b482d20b642d30b742db0afc2a80a6828f0a0026b09882540940251094024f093023e08bc22708a422d08f8250099c2830a982ca0bbc3140ccc3480d683770e503b40f403ed10584341124453116046511b446f11bc46e11a4460119c47411b045a111c42a103c4020fc43e70f643dc0f703d00f5c3d00f503dc0f643e60fb03f3100c41e10e845e122c4af136c500149855215c859116a45bd174c5e817e860a185c62618f864f197466719c067d19c0668199864e192c63f18d0622, 50162),
    (297521, 0xa0039010002100ac04b015808001e809601c005e02240aa02a80b602ec0e3035c0dc042c147063417e06281b307c821e08ac245098026a09a027b0aec2be0af42a60ab82bf0a582a00aa02bf0a6825e09cc27909ac27b096c29009c8253092023809a0251095c26b09c026b09e829b0bf43130ca832c0c603460d783770efc3ce0f283e20fbc43a10c04611168445115843410ac45f11484651150440115042110fc43910804120f983ea0fa83e0103840810383e70f3c3ec106043a10f844c10b842710fc48513404ee13d85151460546155058b172c5ce17785c317a0609186c61b18ec6501984647192464b191063a18f8664194c629187460a, 49817),
    (298589, 0x2d000004d011405d01bc07a020007f01cc08702d80bb029c0a202600a0034c0e0035c0fa04cc13a052816a056c17f07501f6084823e0914234093027009ec2a00ac02a90a702a10a382830a7829c0a782aa0ab028609b0276099425209d027e09ec27f09f02730a102900a642b90b342c20b883040c083030ccc3480d8c3a30ed83bf0f0c3c60f6c3e9101440d10a8441105041610e043510b444e114043010a843a1078407104c40d104842d1050416109841a102440b1068419107445111144461188454119849713184db13cc518145c529157456016085c117345ee18285e9179460d18f0642190064718b86461900614186866f185c634189860c, 49505),
    (298795, 0xa406501c804b00e406701f409b028008602700b202f80a402cc0c603340d203700ee03c80f3042013b05a4176063019f072c205085c23a090826709a826709e02820a3c2810a3c2960a482940a4c29e0a9c2900a1827a09f027f09e827e09ec26e09a42820a3c2a30acc2aa0ac82b20b1c2d60b843050c5c3380ccc3500e1439c0e983b60f7c3f00fb83f70ffc423102840b107041e110044610f443610b0425107041b107842a10843ff0fe8414108842110b043e10e042a10a0435112444e114444c11c448012544ac13084e713ec51614c4541157456516685bb17185d51770600186062d18ac62d188862a18bc63418f860917845fc18f4636184060f, 49220) ]
  | 148, 140 => [ (295322, 0xc008002e011c055016005b012803e015c08a02980b7033c0e103c80fa045813c057018006a01db084424109a02870a4028d0a3828e0aa82cb0b342c20af82a70a3c28609d027d0a2027d09d8272099c257096824808f0244090823d08e4236090024e09642640a202a40ae02db0bbc3000c5432b0d103680e443b40f8c41210c0448118c46611b046c118c44c113c46411a4470116c459114843910b043610ec42a10583f90f803da0f343cb0f503da0f703e50f943e90fe440c105842c113846612184ae13384f0144c531151855d15dc59b171c5ed185863418e463218d063518b863b194865d19706521910649194863d18bc635, 49893),
    (298170, 0x38053011403700b804101d406c015007e022406e02800a502e40a6027409402ac0df03b80d6035811304a815a06341a907401ed084423a094427f0a9428f0ad42b40a642b30b502b70aa028b0a2c2b90af429409b82870a6c271095c25f099426d091022a092c26c09c825f09d02a50afc2ce0b8830b0c983370cf03330d683800e483ab0ebc3b60fb041e110c43c107042b117c45e10e8421108c44a1104429102441d1198445103042310b844210d44120ffc3fa0ffc3e70f70404100c3ed1024432112445b121449312c04b6132c4fa14685361510554160c5be1768600187462e18d063a1950673197c64318805f9189061c18b860017d061b191c627, 49542),
    (297696, 0xf0057025809a02d80af025408f01c4077017c06902880e1041411e042c10f046811804080d103c810805441a4076821f093c29b0aec2b80a9427b094823908a821e08f026b0a802ba0b743000bd42e40a7c264091c22b08881fd08302510a042bc0b502ee0bbc2f20b7c29909f826f09bc2900b2c3040d543940f683fa100440d10003ef0f243a90e0438e0f1c3eb107846112744c3130049411804250ff43bf0e3c3870eb83d5101844c121c4ad12e04a01198440101c3d10e8839c0efc3f911844b3139c50a14b454f14fc52813d84c6133c4f7143854c167060619506891ac86951a0463d17f85d516fc5cc16d05c3180c63018f465318f0650, 49240),
    (298091, 0xb402a00d809e02e40bc02e809102ec0b902fc0bb02cc0b603600c803640fd043c127051c13504dc15305bc19907401cf07e81f608b4255093c25909fc26809b426b095825a09d827f0a7c2a80a2c28409d42770a702a00a082780a0c27a09f428b0a842be0b102c20adc2d40b682df0bbc2fe0c803410ca03400d743870e583b20ef83dc0f303db0f883f90fd440b0fc440f1088403104842210a0442102c3f9104c4221038426109042210c042b10944501154461113443c113c4531150475123c4a4128848e12b84ca13504ec142c518151c555158c588171c5d0177c5f217b05e4178c606187c627187460518b465418e461f193862118405bc, 48973),
    (297210, 0x1000000f02640bc03380a3024009e036c0ee03640cc02bc0b1036410e04b00ff047814c05a0167050c15a06681cd074c1c906e81e308302470950270089021408cc2720a2c2770a1c256091026d09dc2950a482940a0c2740a082960a682c90b202b60adc2ad0ad02ae0bc02f10c742f10bd82ff0cc83490d9c3740e203540db03880eac3e30ee43c30f003e90f603f1104041610043ec10003fc1028407103841810ac3ff0ffc41e112846b114445e10e442b1100461120448f115044c116c48d12b04de13704c512d84b813304f01428519146c54a154059e170c5ba16cc5d1176c5f617585ba174460a18e463b184c627183c65f1a08640173459c, 48708) ]
  | 148, 141 => [ (295324, 0x2000802000cc04901dc07c021009e022c08b02a409102380a702e40dd045c14705b418406941b6071c1ed088c25b0a382ac0adc2d00b5c2c70b002b60a942a40a8028c0a0c28609f826e0988260095425b096c257093c23d092023708a82380924258099427c0a0c2980ab82b60b642f80c3432a0d0836f0e483c00fc440610484181074438114846011ac468118044f119045c1110459116c44710ec43810a4420109c4111008408100440d10003f30fa43d80f583d10f5c3f3103842610dc445117c48112884be13ac51c151856d16205aa173c5e41828614187063518e064c192465c198464d196863a187863a18a862d18e462b, 49632),
    (297722, 0x20034029010c06801cc083023008a024c09a02dc0b402b00ab02a009c027c0b403240cf03240cf03a011204ac15b06441b907601fd08c425f0a1429b0ad02b00ac82ae0ae82ba0ac02970a4c28a09fc2810a042920a3c27b09c027409b026f097824d0924243090c25709d82940aa42b20b202ee0bfc3140c8c3340d143550d6c3880eb83ad0f183e50fc040f104443a114844510e044410b8420105440b108c418104841a10a84351114443111443f10d042a10b4428106441410284040ff440a109042d110844f117c47612844bb135c4ec141c51d150456116685d1180061e18b0643194c658199866c195c636186c60317d45ed180060218005f3178c5ea, 49270),
    (298692, 0xc005d01c407101c808102180a002e00bb035c0de031c0b602d40c503800f203780fc048c13504b813c05c819c0728200080c2200940250094827509e827e0a88293098c2760a6c27c0a2028b09f42980a7828509e027509e82870a1027d09ec28a0a6c29d0a5429f0b2c2df0b4c2df0bb43040c4831e0c8833b0db03910e903ac0f083cf0f9c4060fac3f91080427108441710484061078422104442a10c442510b44100fe841b10bc42b10c842010bc447112c42f10f045e1164469119444b115c478120447f126c4cc13884fb142851114ec584163c59617305dc17a460a17e05ec186863a18fc63518c462218a461d180061918fc62a184c60a, 48974),
    (298356, 0xc05702900d003540b4028c090024c091026c0bf036c0f7043c11c04500f903c410e04bc14104bc14105e81b0079020508e424b094c26309b4270091822b093c2730a14265093826309a425d09ac2a00af829d0a0c2820a2c27e098c2800aa42b40ad82c90b902e10b882f70be82f80bd82f50b642c60c0c3570e0839b0f1c3f80f843ab0ee040610bc4040ff040f100c3e20fa042610f44201070426108c40910084151068422107c426109c41710b445111c84a012f44a3116443a114845f119447012584c112e44b6137851014c8530151c56415a456516105ca17f060e18046051858621187460a17ac5f2186c644199064718d061b17785c9, 48703),
    (298735, 0x6c04802140a3029c0c003580a402dc0ed03380b303e40f103240f00414105047c12803e412e054014205ac1d506e41c6085023707f4245096023d094c25608d025109e426209b0288098c2530aa028609b829a0a9827b0a702ab0a7029d0b1c2ac0ab02c90ad82bd0bac2e10b6c30e0c142de0c4034e0cb83520dc43660dd83a90ed03d20f9c3f40f843e9100c3f7102c4220fdc3fd10743fd1008419107c402106c41a0fe03f8109842510d0441112c45611a847011bc4a6126c46711cc49f11b849312fc4c512944de13944e21424522147454a15a856816985dc17205ce18705eb174c603186c5e5181c61a182861a1904639191462817e45f6, 48447),
    (296155, 0x6800b808601f00a702840e4024011f031c105039410803f0125049c12505dc1520680159074816f06d01a007f018307701bc073c1e207881cb084c26a08b8256097c2780a0426308d424c095c22b0920241098c2b40b7c2a00bac31a0bb42e70b742d90ae03010acc2d50b6c3400bec3640d603910d803930d8c3590da83570d643730de038e0ed83b30f9441910203e210303f60f243e30ee03c2103840a0f8841711b8466121446a124848112b842911bc42411fc44c11d444c12904c913304d513ec504135c4fa12b84b912e0509132854115b455816385b7167058716f058816bc5a217085c4181462e18ac63419a465418f064717ec63e, 48181) ]
  | 148, 142 => [ (296467, 0x1500a4044019c08b02b80c903480d303580e303a80f9041c120050015a062c1ab072c201088c2440934250098426d09c0261096024a0920259094023e0918253092822e08e025509a827e0a242920a682b30b542f40bcc2ef0c082e00a8027409dc28209c82610a002a50a942b40b903190ce835d0e543a70f1840a10f4459116845a11dc46b111046011d4453109441610884070fa03fa104c40e0ff03f90fcc3e40fcc40f10a4436111046211a046c118c47711f846a117445a117446111e449012644c513e8522150056816505aa16745a516e05c6172c5dd17fc609186c6401940659198c67c19f866a197c6611970653, 49358),
    (299761, 0x6804501bc09202900a3025008d023c09702ac0bb03200d5037c0f4047c14c05a8173059414e052416006441d6088025c0a2c29e0a582980a802960a2c27a098424b08d4216081021008a424a0a002a70af02c70ac42980a642a10b002d60b7c2e40b5c2db0b6c2e30bd02ed0b682c10aa02b60b603050d0036a0e303b00f383fc1088442113844210b0416104442810cc43610dc42410183eb0f703dd0fa03f91004410109843f116846d1218496127449c121846a115043d109c42a111046612444a812c84c2133c4e613e451114a053b156c57316645d41848646196c658194064718e062c18a862a1898621186061918bc64d19a4683, 48993),
    (299148, 0x23010c06601bc05d01a80ae03080ca03d010403640a802d00b502880ee044811e04240e90450108042411f051416e06641e609042840ac82d70b682cf0ac82ad0a9c24e0890214083024008fc26409f02960a802970aa42a00a2c2770a102800aa82c20b8c2f40b202ec0c0c2ff0ba82be0b2c29f0a742b70bbc3290d843950f243f2102443b10dc436108841110cc41010244121084428103c41e10444050fe43d70ef03cb0f383de1080445118848312bc4b812644a61290479112c42b109843010c8449118047d12a04dc140451d143052414c454515e85bf1804611187062c1898634199c64f18f462c18385f317985e217c45f018c064218b061e, 48706),
    (300244, 0x100e004b013c068021808102880d403100e003ac0e103700d003740e403f80f7041812804bc12e050416f062c1b707041c9080421508b023609542690970269094c27409dc267099427409b82540a0427509ac2860a342a50ab02ab0a982c70b4c2b30b382cb0b082ce0b842f70bb83090bc02f20c0c3060d1c3670db03670e043ab0ea43cf0f9c401103c3fd0ff44091078415106c4200fe04000fe03f70fdc410108c42610a43f7106c43410c845911c048f11c8468117c464123848b12604aa122847412244ba13004da13b84f713fc50b14cc56b16485a716e05c817385df181c60917e061c186c613189061a18c4630184863019446481880655, 48424),
    (300044, 0x9806602340b003480c903000d403b40ef03980dc03380c2033c0e8040c119049013204f413d056c17205c818706a81d507e422909682790a742a50a30272094823a089c22608cc245094c25f0a082aa0ad42b00a9c2ad0ad02bd0b282c70af42b50aa429d0a882b70b8830c0c8832f0cf83400c902f70bcc2ee0c0c3340ddc3cd105845711c446910d83ff0f5c3a60e483b20fb041310ec46c120447311384110f303a00e643b00f8c40b10ec47c12944c113304cd12fc49d12044641154464119847912584bd13784fb146052d14e453e14e0537152c56f16345c017ac60b185861a18bc63d18ec62517e05cf17085ef1894643193865618cc60f, 48187),
    (281863, 0x7003c011805701d809e02e80c603840fd048012e04e816005f41a007141cd07481ca07201aa061817805801550528146059018306c01d007941e707a41e707ac1e507681e507f82090828206085c225085021e095029d0b142bd0b102f00c803370cc832c0cc033b0cd03180c643280c8c3130bf83030c643220c683230d1435e0d403350cf03570d5c3430cb83320d343690ddc3830e5c3bb0fa440f106c42c114447412544b112e84c112b449011c8459115044010c8436111c457119847111d848e12c44bf12e04b013284c41290492122c4a3129049612844c613ec50b1480541156857315d857516405ab17145dc17fc62518b863f, 47957),
    (283064, 0x3c02600bc03d012c06101fc09c02fc0e003f811c04e415205a418106741af06a41aa06dc1bb06f41b0067818905b414d050c14c057016905f019f07301fb0888241097825808c821807fc1d706cc1a1066819806f41f908fc27c0b243230d943890e6c3b40ed43920d783400c6c2e80ae02990a1c28d0aa82cc0bac30e0cf43760e3c39c0ed83d00f643be0e703720cfc3180c1c3020c0c31a0d2c38b0f1c40c11a04bb13684ec13f050013944b5124846f1110423107c417107c434116047512304a812dc4bb12d04b012cc4b0129849b127849f12984b613204dc13944e813c8500146052d152c56a16245ab172c5e817f460d187061b1838606, 47782) ]
  | 148, 143 => [ (290214, 0x25013805801b005f020407902b40d50374113045c13f059816906ac1a507341e5080021a0840251095427a0a6426b0a1c26909f42920a4c2a30a0429309e82820a1c25d09dc2470964258092424b08a8239086c23108f82310940242095026e09982a40a542d40b703020c483280d1034e0dfc3b70ef03e10fa43f6101c42e1128450118845911c847011d84611150448114c449111043b106c3fa101c3ef0fb43e40f7c3ce0f683e50f303d70f383eb100040610a041210dc44911e049e12f84e213604fe144c511154c55015f859e16a85dd16fc5f117b45fc1868618189061f18c464c191066c194063a188860e, 49498),
    (295045, 0x6009803300b804601b8087026c0ba02cc0b002f00cd03840fd045c12b057818406e81e207d8201087022508b023f08e421b084c1f807c01fd085c21d08e423908f025e0a1c2990acc2c10ac82da0b6c2d20ae42b209c426b09402440904260097c27b0a742950ab02c10bb43110d503530d9c34c0d0c3330d9c3760e4839e0e783900e943bd0f7c428113c461116847911a848d121847a115c44f108c41e102c3e50f383cf0f283ce0f903d60f884081050423112845b11dc49f12bc4be135c4c812cc4c013144c813d850c142c52214c052814f856415b458c16a85be1764603182c61b18cc643196867f1a2466e1990658191863b, 49155),
    (296755, 0x2c0000000000000000100580430138076025c0a903740ec03e4132052017f06b819806f01cb072c1d907741e807e41fd07d81f107a820808101fa085021e084023a086420d0884229093425c0a4c2990a1829a0a9c2820ae82ca0b6c2d10b982d80b042dd0b582b80aa42b50a8429e0b402f70c243150cec3380d2437e0d203740e743aa0f003bf1088401105c42d10d042f110843c113c46511ac46f10c844710a8408105c4090fb44040fec4020fec41e10e043e119046e1140477125849a12904cc13504e913d44f713f05091434521144c532152054614f8548156056e15e459f16bc5d21798606184c64119b867f1a0c6af1ac86c31b046a6, 48763),
    (294922, 0x5403c017006e02680d303e011304b012303ec0e403b00e803540e4043412604a015406681cc07401cf07401dc07341b406d41dc07a81ee085c2430920241094c26609a42740a2c2940a7429a0a6c2a30ae02ae0a3c2870a2426408f42470934249096c28a0ae82e50c6433a0d643750dcc3750e343a50eb43980e4c3890dcc35e0d3435a0dd037c0de43a60f543e30f9840d10c8434110c463117c44110e443d10ec43210bc42810d443610644051080431109043811dc4a612904b213004c112e84ad12944ad12bc4b112dc4e4141c51e152858116945a716cc5aa166859f169c5a016cc5e117e85f3185863a190062d189062e18c0630, 48508),
    (297362, 0x1200a004701a408c02a80c603800f4041411f04b012f04c013304a8122047811b048812e051817506ac1d9080c21e0894223087020a07e81ea07501c907401ec084824109bc29b0b0c2de0bc82ff0bf02e90b382b20a6028309b8254091423c08f024a099c2900afc2f20c8c3580e383b30f383df0f883d60efc3a00dfc3610d0832a0c943290ce835a0e043ab0f583fc108444b11b8484123848711c845810f442410383fa0f8c3d90f8c3fa106843b116847612544b013104d613504c312c44a612a84b412f44c213304dd13c050d14b8549157856f16185a216ec5c617185c517045c417485de17a85f217f061018d865019ac67c1a10683, 48267),
    (281867, 0x10000000000000300000000000006007405c02a40ee04ac165069c1ea088024c09b026e099c23a07f01c1067c158048410c04140e703540da03d411504e4146055c18e077421309082850a7c2a60af42c00aa42a109ec24d08c8229084c20c086423d09342730aa82d30c5436e0e6c3a10ef83df100040e10343d40e8c36c0d243130b982b009b423708f825f09a02830ad82ec0cc43820ed8403115c48912704bd13504db133c4c9129046e113843b106c41610443e70f583f5106c44511d448712704c113e451514845241498511140c4e112f44a3123045f10e043810c042c111047912cc4f2149855b16045b3178861118c065c19e466e197865f, 48041),
    (282719, 0x140320100085025c0bf03180d603800f904b413c0588165063c1a607101cc07981d106d4186058c16905d416d05b0190065c1b007041cc07a01e306c81a6066419805f817b06681be08102470a6c2c60bb031b0c382ec0b4829409d0269098c2650a002bc0c003500e503ac0f283a70e883740d483410c8c3090c283170c583080bf02cc0b142c40b282ec0c8837f0f6042511644711158446109c3ed0ecc3ae0e943d81068458125c4dc13c450813e84dc125c46e10ec41f10b043011cc47a12504bb135c4bd12a4493124c4a512904a712ac4ba12c84c1135c50314945121470525150c55f16485b8174c5e317685e7180c627191463e, 47743),
    (284877, 0x3c02c0120042016809302780b2039810a044c11e054018106601ad07141d806f41cd07681c806f01a4061c181060819006441b0067c19d06b41b607401e607e81f307501d306cc1b507801ff086024e0a2429d0af42c00b602cc0b942ff0be42fa0be43050c9832b0ce43470d603760e1c3800dc03640cd83370c3c2f70c042f00b882e40ba83040c5434e0de437e0e2c3b90f2c3cb0f883d10f8c3fe107c454118c47f123c49212a04ae12b04b612c4499121045810e4443113845c11ac486123c4951230492129849c12984bc12884a412dc4b312c04d913d44e813e4519150c56015c458e16a45b816f45cc1800610183862518f463a, 47549),
    (286704, 0x2401f00a403e0120057019c08302940cf03d410d048013b058418106801b4071c1ce07341ce07841e3076c1c0069819c06801a6069c1b206e01b206a41a907041dd07c01f407ac1df07781d007401f808cc2620a242a60ac82b50af82e00c183240cb832a0c9833a0d1834b0d7035e0d683590d7c3590d3c33f0c8c3130c383160c5430c0c203080c3c3220cd43480da43850e503b00f383d20f4c3e4102c43a11a4486124c495124449812844bd130c4af125c47d118444b114c46011d847c11f847711e44831214486123849d127849b127c4ac13084d613644ed140851a14c454e15b458816705a416d85d417b0600183861b187862a18b862b, 47353) ]
  | 148, 144 => [ (288118, 0xac03e016c05501d407e02b00c5039410704c8139055416906441a107001d107f020908a824209382720a202780a182920a602990a7c2970a3828009f826409fc28409f026208c0223084821c08d023008c0218082820f086423308e02770a0c2a90a9c2a30a9c2ba0b8c3150d1835a0dc03700df43aa0f2c40810bc45f119847111704611194480121847f11c44481080426103442f1080423104841010443fd0fc03dc0f703e80f643d90f183a60e983bb0f503e81020426113447f12844be13704fd145c52f150c55f15ac578165c5951664591167c5b917e45fa18105f8181861718c4649198c66a196c645, 49264),
    (294450, 0x15007401400880100030027013007f02f40e503ec1070468137052416305e019006941b5072c1d907701ed081821608e4253097c27809cc2770a082880a3429e0a702940a1c27909ec27609f828809ec27409b825b096426409982710a0c27d0a282890a282960a842b00afc2c40b5c2e00ba43050c6c33a0da03880ee03eb1020432113c46011c0481121448e11fc472117043c10b0424108842d10a842b10944121044415103841110403f30f703c60ed43b00eec3cc0fc440b10e846412204be137850214d0549157857815e057315e056215705601564575162459716ec5d317a061918a0646196065e195c66e1a586b41b506e7, 48919),
    (301563, 0x28002000000000000000000000002c02c010c06e027c0d2040c12c054817706c01c907881ed07a01ea07a41f607dc208083c201083420807d81fa08482130854215084821f08d023c08f826609fc2810a4c2b20b002d90be82f70bfc3030bec2f60c342ff0b582d00b342df0bcc2f20b502cf0b782ed0c1c3140c5c3260d3c3700e0c3a30ed43e0106c448112445d11a446011bc48011a4457116443d110044a10b040d103840f102041610003e80fc83ff0fcc40010ac43b119848d12444a8135c4ef1404538153c54a1580569152854b151c52a14d453714d453e159857815f85ac16f85d6182063119206711a1468a1ab86c91b846fd1c4471d, 48579),
    (294114, 0xa010c080034410604d0150056c15704fc11c045410a0438110049412c04841160410119050c18806dc1de07f820e086822808e424a0944267097024d091023b088c22e091425a0a302a10a7c2980ac02ab0aa42c30adc2a20a2825b08c821f08c42420a502e70c883670e5c3a90e5039b0e6839d0ed83ae0e4437d0d3c32a0c9c3340d4c3950f243f710144110fd43f31008403105443610fc44310a440e0ffc416107c42f1118456116045d11ac46a12204a112e04bf12d0491119444210cc43311a449b12f44cf13c850b14cc55a16245bf17ac60517bc5ce165c55c14e0539158c59817005ea17d8603184c632195c66e19dc670, 48272),
    (291046, 0x12010808003180f2041c11f049c11f0444103041811304a814205a018f068419005dc17705d8169058416206101a306901aa0768208088c22a08cc246092c23b08a823f09c02830a1c28c0a4028f09d4256096026709bc26909802750a702bc0b582f80cac3440cb831a0c4031a0c843170cbc35f0df438e0e2c3910e6c3980e283760da836b0d9036e0de43940f203e10fa83fd100840a103440a10644341124451116047011fc47c11c0459113044710d842c10bc44411a047b12204ac13584e713744db13a84ef137c4ca136c50e14c0540155056515bc55f1528546152854a1528561164c5c5179460118b0649196065418f863c, 48006),
    (290220, 0x40000000000000001100a004801d80a5036810604c015705a817405c817105a016505b017005f018c06801ad06f81be06b819505e4164054815805ac18306b81d7084023f09a82860a742a60a882a20a4828209b0257091823708e023c094026a0a242a80b182ea0c103290cf434e0d4434c0d083380cfc3460d3835a0d8c36c0dc837f0e083830dec36f0d883500d303440d2c3550d943850eac3db1014438117047c12584a412a84a3125c4791154435106c408101c41710a0443117847912644b113284d813944df13684da13704e813d04fe1414509143450b1450518146851e14b0532150c55615a058416845c2179060818ac64819ac6871a606a2, 47790),
    (284241, 0x700000000000008005c05c02700df046c169068c1e0089c236090c25608e421b08201f706e819f060815c04f012e047410f0468121047014d061c19307001f008d423f098c26d09c02970a3028d094425f096425f0998255099c2630aa02bc0bac3060cc83660e083bb0eec3d10f3c3e50f3c3990e2434f0d4030f0bc829f0a442970a002910a002ac0af83020d0c36c0ef03de10f045a12704a013004da13644d9128049911f4487116843710c841010dc4341144438119c48612344b113184dc13644e7138c4cc13744d312c449d124046a116c47211d047b12884cf13b453115c859817385fd184461918dc6531924657194063b, 47589),
    (286153, 0x480200118045018c07402a40b6037c0ff048c14e05a819806a01bf07401e507e81f607701d307501d006a01b206581a30650193067819306881b107141bf067c196062819d07141f708e42660a0c2a30af02aa0a9029a0a802950a882b90b503000cc43700e683b00e883940e003560ce031e0cc83290cd833f0cf43310c8031a0c3c2f10ba82d40b8c2df0c0c3300de83c30fe843e11484661124455114844a112845e11c448b12684b712d04c513004b9129c47c1134451116046711d447a122047d1248491125048b12344a1129c4a312cc4b713384de13fc51414d4540154c57e164c5b416fc5db17f06011848618189c62e1908636, 47355),
    (289845, 0x10000004402f00f0046015007802480a202ec0da03f4127055c17e06581ab07441e107981fb08302170834208080c1fc077c1b9069c196065818f065c19b06441a3064c19d07341eb080c21f083821208e423509682740a8c2f80b902db0be82ea0c3c3330c2834a0e2837c0eb43860d8438e0d8c3640ddc3480dd035c0c1831b0b942ce0be82bd0ba432e0c5434a0d203320e343950edc405100444711dc46211d046f11d84aa12d04ba13604b812d049d118c47c1208490128049c127448c123c48311ac46e11d446d11b846d11e8498123c49f12d84ce13a84f314845401560577160c5a517305de17b05f617fc614185462418c862f190c646, 47165),
    (291047, 0x1400ac03200c0044013005c02000a602e80d603b00f4043c1330534166062c1a106c41c307501de07801ee07e01fe081c1f807901cf06f81bc06f81c407241c206c01b206f01bf07341e607e820d08b423f091825d09b027b0a902d10b9c2f20c1030b0c4432c0d0434a0d8836c0d943690db03580d2434d0d303490d383420c9c3190c4830d0c783310cec3440d483670dcc3880e883be0f84403109c43f111844d116846b12104a012944a612a84a4125c49c1290496125c4a2126c4961238475118c46b11d0477121448d11e8475121849312b84d513a44fe147c53a151455e15dc57c16485b7174c5ea17e45f417dc5ff187062918ec63f18b4623, 46950) ]
  | 148, 145 => [ (0, 0, 0),
    (294772, 0x30000000002c02b00f803e00ec04e01cc09c02bc0c503640ea0428132053c15d05b817b06441a707041e007d01fb083422208b423b094426409d026e095c252095026c0a1c28c09e426209902750a1c2960a682960a1c27d09d827809e82750a1028809f02760a102990aac2c90b702dd0b742e80c2c3260ce43450d7436f0dfc3aa0f4c3f7105442d111044a113c46311fc48711dc46010fc43610d843e111c438107c411103c40e102040810204030fc03e50f843da0fa83fd107043110e844a11c449f13404f714185021460537154c56615ac56d15b056c15c4589166c5b917445d817285d317c0621191465f19b467719c06741a606bc, 48710),
    (301369, 0x30034006003802c00e404d01e40a303200ed044c12a052c18906ac1a806d81ce073c1e507e01fd08042090860213084021c088022a08d023208c822708d824408d8237098026f09e028d0a942b50b142db0b6c2e20bd82f10b682da0b582e00b582c30b202dc0b9c2dd0b682fe0bf831d0c683100ca034c0de43760df43a90f5440e1048430111046311f0477119c45c11fc4851160440114044210ec424105c409103841810003eb0fd83fc1004409105c436114847312504b0130c4e714185181494537152c550157c5561530558158055f158c56d15e458716885b617545f6182062119146661a0869d1ae46c61b5c6f61c0c6fd, 48360),
    (292221, 0x10005003c01c809c03440ea04a412a04b8119044810d03d8108043812c04b412a0498146051814e05c41a306bc1b206b01ba06fc1e107f022909582650a0428a0a3c28109f827a09ec26f09c026e099024c0908250097827009e027f0a28277099c25b09a82710a102ac0b803370d1434d0d603740df837a0e6c3a20e8c3ac0de03700db83870e7c3a60f043d70f883d60f203c00ef43cc1010424110c4531174457113c452115c453117c4521140442112843b10e8445114046e11d84851180462113c44a117848812844c713b451914a454e158c58116505a116bc5ae1688563159454e158c56916605bb17845f9181062318e463218c863c, 47993),
    (294013, 0x401200c005a02300b003640fd0400115047011e04c813504f414c04f813404a8136054c15d057815b0530162059418d06c01c807581ed084c2420960267092425c097c27a0a582a60a1c27909f42a70a9c27d098425909d827309cc27209b02670a482ab0b342c30b903060c6c3140c883450db435b0d8c3710e243a10ebc3b70e6c3730e043a50f043990df03980ef83e00fa43e80f943e30fe442f10bc430105c4411150454112045c117c46c115c462117445511184401108444117c47d1250493128c4a713684f013f0504143852c15185691634584161456915b857715f056715b855215b057b169c5bc178460218f065d19f4667197c657, 47774),
    (297131, 0x100160040021015008c0320101051c17b060c17c05c81660534123049c12d04e414605e81a4072c1d907941e407681b4068c199069c1b307301e8083c2510a402b10afc2d10b542d50ad82b60a982a60a702760950228081c22409602940ab42cc0b703050cb835a0d8434b0cc830b0c643410dd038f0df83720e0838e0f343f70fbc3c40e303750dd83850e403870df039e0f1c3f1108c43f118446211f049e12b04c712a4484115c4210fdc3eb100041910bc44811dc49c12b44b113084d513584bf13204c113544e81438531151455e15dc57015d457815e058015c8584161458316245a617105d8177860b18a46571a246b81b706f3, 47509),
    (284061, 0x5005003e01fc0c1040414005bc18506581a706e01d5080422408cc22507ec1cc06a01850558134048c12604e0151059417d06281a506f41d907c4204083821b08b423b09342530934255097426909e42910a6829e0a942a80ae42c90b802fb0c9c3480dbc38a0ea03af0ec83b00e9c38d0db03500c9c2fa0b582bc0ac42b10afc2ce0bac3050c983540e003a60f203f1103442b1128476122c49f12884aa12a44ad129c49a1240475116044610e0427106c42510f846812444b113084c813484cf13344d0132c4b812b04a412984b112c4498122049312e04ed14ac55a16105a917145d6179c5f6184063a19646571938649, 47388),
    (289533, 0x3003001c00c804501a008702b40dd041013905a019006f01df07e8211087423008ac223085420507c41da06f01a3064017d05ac1680584168060019c06f01db07b81f9082022008a823108f824a09882780a3c2a80b142d40bbc2fd0c3c3200c9c3320d0035c0e0038e0e883b50f043ca0ec03900db43470c6c2f40b382b60ab02b30b082d20b9c3120ce83630de438f0f0c3ec104842f112c47a12844bd13404d513784d613184b3125c4791190458119847111e0484123448e1244491121c489121c487120c48211fc4871224495128c4b813384e013f851d14ec56016105a317185dd17ec60f189062f18d863f19006401914645, 47193),
    (290340, 0x9003c02300e00490154060020809f02bc0be038010e049c139053c16806141a007081d407681e107a41f007b01f207e41f1077c1d207241bc06b01a806c01b506e01c0071c1c507101df07e02080850226090825809d029c0ae02c70b382e50bec3050c743390d403530d583650dc03680d783600d843540d1833e0cc83240c9832f0cc031f0c5031c0c9032c0cfc3620df03880e6c3bc0f8c3fe105443110fc44d118047b122849012844b212dc4ad12884a21270495125c49a125048611f847c11ec47c11f847711b846411b448112404a312cc4c313584ec143452114e455715d058b165c5ae17145d417905f2180860b186c62418a062e18e8641, 46953),
    (293372, 0x80037007001a00b402e00900250144071018c07702700a903000e3044c146057c15e05a419106a01a906d81cc07781f4084c220081c1fb07e01d2071c1dd07941ec07bc1e207201b006cc1c3075c1e207c021008b4234089423309b027e0a402cb0ba42f90c383170c5831e0ccc34f0dd838d0de43600d643580d403420d503610d3c3460cd031f0c9c3270c6c3260d1035a0dac3830e083730e083b20fa040e10a443b10e844f119446111f44a612bc4b512dc4b412cc4ac126448612444a2128449c1244478112844811e847e11d8490127049a124c48e12a84dc141451d1518563158456015a857415f859f17a0616185863118d861f1844604182862b18e0645, 46604),
    (294860, 0x38049012c04100bc027019807c02b808f01fc08c02a00ae03580e3031c0f203dc121045812f04b815f064419d06d81c907e41e9082020d080820907ec1f307b41f107241c807581c407641ca07b41f1082821b08a8250098026d09f02930a782a40ac82b40b082d10b402de0be83000c383290cbc34e0d743620d943810dd03710db036e0d8034b0d2033c0ce83410cb433e0d7035f0db43930ed83c10f90402105043b1108442117845f119445711b8464119446211a447211e048811e8493129849b12b44a912b84ad12b44a212984a912584a012844af12a04c8133c503146452315245631668588165059f169c5df17805ea17bc5f917b461918485f317445e71894627, 46307) ]
  | 148, 146 => [ (286385, 0x1100c0055020809f02b00bb03000dc040413105a418e066418a0600177063c1af06c41ba062c15704dc132054c17b0668183056c132049014d06041c007c81f007741da07dc22c09802770a0428009f427f0a9c2c40bbc2f20b9c2eb0bcc3140d543740d243150ba02e20c0832f0d8c3480c402c40ac02b20b483000c002ed0adc2ad0b383270e143b40ed037d0d943900f4842d118c46511344210fd840610f046311ac46210ec42b107842f112c44910f843b10d844611a047511bc44c109c415108843a116c47e122c48b125849c133050914f856b15f858416505af1760601188461918145d416a059316085891618570153c52e1480511, 49064),
    (280977, 0x7401500000000000005001803a018409f03bc102047813e057417905f41d007981fb087423208d81fc08a82540878209091c29d09cc2820b1c2fd0ba828e0a542c009bc2610aa82a808a01f607a01e306d01cc07081c4072020209ac25b08c8237084023209f426d09ec2b40ba02f50c503050d783e10f943dd1084440112845911243d90f6c43e1270484112c442107c412107444311383f20f4441310983f30f983fa0f383b90f804160f803d90fdc4040ef439f0f603ef0ec03c31034402102c43411a849c12704d7144852e14cc54e167c5a716745b016ec5d517505d9170c5e618445cb16e45fe183c607186c653, 48951),
    (282406, 0x4004403e0130086028c0cc03a8117051414a06481b1072c1f907c8200080422c08a4233094825209c026209f029f0a6c2a10b042bc0a4027209ec26a092823a088821307e41cd071c1c007881d507e420e07e0212084423f091425a0a142870a3428b0ae82cd0b903010cb036f0da437a0e843c50fcc40a10f8448116c452115c45a1170451114c472118044c1124434106040b108441b104c41110084070fc83e30f903ed0f943d90f8c3e40f3c3d10f543e50fb83ea100441910a443d11c44b312ec4e71438526154055b15f859f16dc5bf17005e217185d317b05e917e45ef18286141858625188864a, 49068),
    (288022, 0x4400b002801c00a4033012c06501d809202d40d403e411504b815705b017806441b307301e8080020e08c8242096c26709bc2860a182800a2028809ec27409f827709a0265098c262095c250094c24d090823d08b422708a8220087422e08f023f092425b09e02920a702b80b582ee0c083100c943420d7c3710e383b40f383f1102c427110c457119847311f447b11e446e118c460111043e1108435109c41d107841610103fd0fec3f50f8c3d90f3c3c30f183c40ef83da0fd03fb1044432115c47012284b113604ec13f851914a053c156056e162c59d16ac5bc17305da17a05f417e0601184461c189063418fc6451914644, 48800),
    (0, 0, 0),
    (301382, 0x200080000000000000a0054018008002f011405a01b009202f00e303f010f04c416805e818406981c607441cc076820208402160854217086421b088423108d023a090423e08b4230092c25709702660a002840a1029d0ae42ca0b482d70b682e10b782dc0b9c2ed0b742c40b2c2e60b842d40ba03080bfc2eb0bec3200cf43420d7837b0e3839f0ef83e01004421110844f116c46311c447711bc47311cc46d11444461118439109441a10584060fe83f20fe040110043fe105c43510f844411b44a913004c0138450c143451714e055c159c56615a456915a057115e457e15f458b16785ac16ec5d617dc61718b464319706831aa86bd1b286e51bb86ed, 48100),
    (292682, 0x13006405b015c06201a007103100c5039c0c80350107049c12003a80fd0460141050c0f6045411b058415e04b814c05a01c1064419a06cc1ce08b42020804220095829609a827409602a10ad029309c423e0a4429709ec24108dc27409d027a08ec2480a6c29e0a5c241095c29f0bb83070b2c2d20c2c3660db43560d1c3630f443e50ea43620dfc3e20f343af0dc037d0f543f70fa03b60e9c3e7104c41a0f9c3fe10b046e114840d109044f11c445b10d044311544831194438112844f128846610f8443115449b11cc45711cc4ba13f44d313c84fa1528579156456215405a216ec59e15a055d16fc5b916e858215f05e317585e816fc5e0186860a18ac5f7, 47721),
    (296838, 0x70084041018406f02380a803200e703e411304a412904a011e04bc12c04e011f047c13f054814a04a8125051815e061817f06bc1c507501e9086425809a026409fc29f0b042a30a9c2b00acc29a09fc2980a902a40a2427709cc267097426409ec28c0a0426409602800af42e10bcc3130cc83410d083690e183c10ecc3960e3c3b50ed03ae0ef03c10ebc3b20ec03e20fd03f50f943d90f9840a107c42510a043b1098423109444c119c4621138452116844c10d044b1190472112043d114c46d11c846412344ac13344d013ec5341520555155c57c16945a716b4595167059d164856d1594584163458b16545b017b46071848622194067319dc679, 47520),
    (295892, 0x5009003b016c0a302540e403c00f804e4125052817105b017c05a816604e4161054c153060c145064017005a819006001c706fc1d208001f508ac22809602690a082a20ab02cf0a8029e0aec2950a0427d09f428d09b827509e426709782700a842bc0b1c2c00b883190bec3320d4c35c0db836f0eb03930dfc38b0e443b40e343a60eb43990e7037a0ebc3ae0e9039d0f2c40e0f74401104841410fc443123c47411c04611154460111844e11444531144437118444410dc4651188496126449013444ce13c05101440545151456a15c457415d455e15e054b15c8566153c573152455d15e057416bc5cf181462719606731a406ad1aa86be, 47254),
    (289701, 0x4001c00d009c05202340c703e811504cc15605d819506c41cb07981f607c41e107601d407581b7062c16a0568153058416f05dc18906b01ce07a01fb0864234090023808bc236093026709b826e09c02760a002870a342980ad82c70af82b50b202f60c7033a0d283630df038e0e6c3af0ee43ad0e683740d0431d0c6c3220c202ef0ba02f80c403360d483700e643bc0f383dd0fec42b114446711b047512484af12d84b412e84b4125046f1138441110844a112c447111c45b11ec49412c44ca13884ec13ac4df139c4f613d84ea134c4ca13644e913c44ef13e0518153056d16085a6175460418686141860636198067719f0672, 47119),
    (288993, 0x70000000003802200e0052018c07602300a7033c100048c15405e019006ac1c507881f9083820d084020907ec1f707a41da07181a9067018a0638189064c198064819f06a41be07501ee080c20f084c21e08cc24b09b42950aa02c00b442da0bc030d0c8433a0d443530d8c3670dd83850e2c3880e103760d6c3520d0032c0c883070bd82e80b742ec0bc830b0c7c3370d2c36b0e303a70f683f51048435113c47112484a512e44be12d84b012cc4a812b84ad1278492120447511d047d120848f121848311dc46811cc47611dc48011fc484123c4a312cc4d113984fe148053a156857b165c5b117045d7179c5fe184c62518a463018b863018d063c, 46987),
    (292120, 0x400380270118056019807101ec09602f40e7042c1250534179065c1ac06dc1c9079820008081ef07b41f007d8203083821a087420707841b4060c178061419e07041dc07a81ee07901d207681fb088824f09c828b0a582a10adc2d80c343440dc83860dcc35d0d243410d343590de43920e303810d903480cfc3230c543080bcc2fa0c2831a0cd03450d4c35d0d743620e243b80f843ff1024412107c43911a84a313704f813b84c9124c47611f049712f44cf13704cf126c471115c458119846d119845a111c447115c46912244a9133c4ea13c44f31410529150c55515b058b16d45e6183861418105fc181c61518b464c194c64018c462a, 46670),
    (294411, 0x7003100a804f019c066018c06301bc07f01c0091028c0a602a00d103c00ed042011d04b012c0510169064c1b507481e107941ed07e81fa081420907dc1e807781d3070c1d707681e007581d107401d907f021d08f024b092424c09882990ab42aa0a982a10a9c2ba0b902ff0c5832f0cd83320ca032c0cf835e0e1438b0dfc3670d703570d803660d103230c703250ce43550da83650dc838a0e6c3ac0f083e910304331128453115845911ac476120c47b117446011bc482121849b127c491125c492126849012684a812b84b512a8498124049c129c4a412f04c713344e3140c52a151c56015cc57e162c59816d45c817a45e917e060118585f8182462317ec5df17bc5e7, 46298),
    (297063, 0x3401d00a003500f805701ac07401f8087024c0a702e80c703580e503a00ec03980f4042c12204e414b059c17706801be074c1e607b82050848216087421307dc1e707941d8077c1dc07a01f407bc1f407f421108c824e09b828b0a502930a602980aa82b40b282db0b5c2de0b802ea0bcc3090cb43480d603640dbc3740de43740dd437c0db43670d543540d343420d2034a0d483620df039d0ee03d70fcc40d104042510e044e118846511c0464116444c111045a119047012004881220487123049a12b44b613344c912f44b212944a4128c4a812e44c313204d2138c4fc147052c154c573163859c169c5ba17085c817385df17c4602181c60a183460f1838610186061d, 46023),
    (298872, 0x9405201a807302000a602e00da03d40f303dc0ef0408114046011e048412a04a8137054015d06181ae07101da07841ef080020d084821b084c1ee07b41f107d81f907d81f007fc20f08b025809a02740a0028e0a8c2bb0b242d10b242b50ac02bd0b482d80b5c2d80bac2fe0c583410d4035b0d7436a0e1038a0e2c38f0dec35c0d503640db436f0db43660dec3890ea03da0fa43fb102841b10d0446114044d112843410bc442113444b110c435112c45b11d049712984af12a84ba13344d5135c4d813404b512cc4be13204ca13084c813904f8144053a153c56015c85811638598168c5b9173c5e317685da17685e0181c61a189c63218f064c1990680, 45750) ]
  | 148, 147 => [ (290204, 0x8019008002c01a008a01bc07702f00df03f014c060417606801d706f41b407ac1ea06d41b006c017d05d4163053c0fc03f40fe045010e050014c059018b07281d50804249095022408bc26009c427d0a082810a002920a382b00b4031c0d643700e403ad0e3439e0dfc3770d9036a0cec3300c5830b0bac2cc0ab42900a5c2a60b042df0bf031d0d443590dcc38e0e6c3a40f743f9100842a112843410d0439110c42d10fc43710e044111a0433103c431113445d11d849e128849a126048211d44931264465118446e114845c12484bb13084e1146453915445a217645fb184463b18c062f18f064917f85d117205ad1630577156053314404fb, 48842),
    (278050, 0x20031017006b021c09602f80d503a40dd034c10f043814a0570175065018405f0199070c1e1078c20508442710a10291095426508a023c082423d08b8277094c246097024c095422a08f423f096c22a07e820a080422308fc22708a8217090020e0a1425a0b802cd0c7c34b0d783380ccc30e0c7435e0d7c36c0de83a70fb43f61038413106840a0ff44150fc843e1018430102c4530ff04160f403e30fbc3de0f90427110c44f11304260f903ef0ef03cb0f78406107841e108c41b118444e116444911dc47b12a049612fc4e21440511148454f15c458c16685a516d05d0174c5cb17c45e818085cc17045a616e85b0, 48698),
    (281976, 0x100000000000001c0120070033013006c023c0bc03b0107049015305fc19f06f01da07e8206081020e08a824408e8239093026909b02740a442b00ac82980a4c2890a10271098024d08881fb077c1da07781d707201d407881e307c822208e024008f024609842840a642950ab82d10b682e90c5c3390d583810e803c00f743f9106043e11484401128456119445a117846311844461090434110843e107c40d101c40710243fd100c4060fb43e10fe04040fa43f10fa83de0f703d70f7c3f81008406105443f119448112b84d113f051e14b854815bc589165c5a216c05b517245c6173c5e117b85ed17e060f186461f18c8630, 48788),
    (287824, 0x8009004401900800350128069024c0bd03400e50430135053416305ec19506981ba07341dd0810230095826009c026e09fc2890a442870a3c2810a1826e09a424a092c24a09642590954256096024c092c237088421d0884228088c23208c0242093426c09b82930a942e50bb43030c5432c0cbc34b0d783740ea43cb0f8c3ef1028430113c45f11c04701204482123c46811a8454113843b10f842b10a842210b041c10343f90fc03ea0f743d70f1c3bc0efc3c70f303e30fc041310c4450116447e125c4b9133c4ec1408515148c53c151056016045b7172c5dc17a85ed17dc6011804614187862f18a862a18b063818f4640, 48560),
    (294486, 0x6002000a004c010007c042016c069020409702680a3028c0a903280e9040011004c8156059818a06d41d707c4204084822208b022908a422a08ac22008ac23b0960269098426709c027b0a1028f0a702910a002650950259098426b09e42850a142830a2c2a30ac42bc0af42bd0b102c50b142c70b4c2e40bac3090ca834f0dbc3830e883bc0f403e4100041f10cc43510e043e114845c117846511b44701198455113443a10b8424105c416101c3f50fc03f40fcc3f21010416106841c105042210ec45911b048512944c0135c4f7147854615705681600587161458b1644591162c587162859316c45be17505fc189463d196c6771a0068e1a6068f, 48224),
    (0, 0, 0),
    (292298, 0xb010c06301c8078025c0bb02e40ac03240ea03d80f703dc116046010e047411f04b012d045c134046812d04dc144057c16105f81a206e41c807841f6087c23408dc253099027b0a182780a302960a7428709fc27f0a3427309582640978268096425809bc27f099c27c0a642a80a982b40ba42f90c083310cc03620d543810e183c00ecc3b30eb43b70eec3950ea03b40f043ac0ec83ce0f503cd0f803eb102040d108040710c841910cc42c10f8448113c451118c4741190471117847c11d4460117c46e117846c113048a126c4b012b84d813b451a1444536155855215b8566163058d163459516c059616a059217185ab16985a3170c5bc17305c617fc612, 47462),
    (297705, 0x1800c00400180073022409e02a80c903b8102043810c042c10a043811f048812f04a4129046c12404d01420524158058c16a05f018e06b01c807b0214090025109d42800a742b50b282c40aec2b30a9c2a00a6829f0a5428b0a042880a0028909fc27909b426e09bc27009e42970ac82c50b982fe0c983430dac3840e703a20e983a30eb43b90f003c50f343da0f583dc0f703ed0fc4400102c40e10044031004412109843210d842910c443410f4440114044d114444b1148451115c459117045d11ac47411c448612884c413604fd145453d15585741640597167459f16685961654596164c58f1638584164459c17205d817b4605183062018c46471990672, 47237),
    (300307, 0x1900e404f01b409902f80cb036c0fe044812504fc154059c15a05141430574176057c146051c1560538138050816906c01d507481e2086823208ec2530a382bf0b442cb0ad02c20b802ef0b842ce0ad82a20a6c28909d425d09382590998275099826f09f42870a7c2cd0c343140cb83680e0c39a0e943a70f083d20f343aa0ec83cf0f243a40ef03e00f443c50f383d00f7c3f61014439118045910dc4301140463117445a114845c114c44e1108445112844710e842d1108445113c453118847d12e450b148851f14e45641634593166c5a216e45d316f0591162458515e456f1578572163458c164c5c917f862e196c68e1a8c6b81b446c5, 46939),
    (288308, 0x4802f013807f02ac0d6043413804f4148057c17c068c1ce07701dc07a41df07801d707d01f007a41c10610166057c18106901b807481c507241d707281eb0778213082821e0860221091026509fc28c0a342a60ac02ad0b282c70bbc3040c983470d5435c0d6c3400d8436d0e4c3880e0c37a0d5c3560cc03200c9830b0c042dc0b8c2ec0c443530e2c3b30ecc3b70ef03e0102044210f046c11c8492128c4aa12ec4c3131c4b912384791190460118845711d0462122047b120447011a847212084a712fc4c513004b812c84b213384ef13f0504143850c147054315a858716c05cf175c5df17d460c189063a192464e198066e, 46860),
    (289959, 0x78034013806502580ab03240e4042812f055417c06b41c707101da07b42150864213082420b08181e807501d807781c406b0190062c19406781a406a01bc06fc1cb07341e607c820c08a8242096426e0a682bb0b682e40be43100d1034b0d103560dd03820de437e0e2c38b0de43660d4434f0d2433e0ca03140bd02e60b9c2f90bfc3050c8833c0d183520de43a70f4c3eb0ffc41310f0473120849b12d04c913384c312f44c0131c4bc12d849f127c48b121847a11d8462117446e11c8468113c464119846e11a047b12644c013044c613a451814f854b15a857a16485a616ec5db17f860d187c626189c63418c862f18f464e, 46701),
    (295910, 0x1100a802d00cc044014005a01b409102d80db03e410f048c144057817906101a506b81a006941b907081d707b020c085c216084420808201fd07c81e807a01dd07701db07a41f307e01f507d01fc084021c08fc25309e42900a982c30bb431e0ce834c0d603620d483500d1c3530d8835d0d6835c0d7435d0d2c34c0cfc33b0cb432a0cc43470d5c3600de037f0e3838e0e743b10f203d60f803ee102041310bc44f11f449612b84b312e04b612d84b012b84b912c04b012884a1127c49a12284721190461114c45911b849012884b212f84e313e451414d054f158c56915b4574162059c17085e71814615187061d18cc6401904651198c653192c649, 46335),
    (295679, 0x78048018805b018006801d808b023c088022c0ac02b40a1029c0ba02e40c103540ec042812d04f815105ec19b06b41cf07c820f0874220089022008441fd07a01d507381c5070c1cc07581d307701f1081c216089c23a095026309d82880a7c2b70ad42af0adc2cc0b282cf0b642f20c2c3200cfc3510dbc37e0df83790df83810dcc36f0da03600d543440cec3310cb032a0cc43410d6c3750e443bd0f7840810684391168461118046511b047411d446911a847a11e046f11b447211d447511d8489128c4b312e04b312ec4bd12c84a712944a012784a012b84c3136c4e9140451e14e455515cc591169c5ba171c5d817985f917ec608184c60217945e217dc5ef17585c0, 46001),
    (298011, 0x22010806001cc07602340a702e00cc039c0fb03f80ed03bc0fa03ec0f703cc10e04d814d057c16f06701ae07201ec083822c089821e086021508141e7075c1dc07801dd07801ea07ec2050840232092826f0a1c2a20af42ba0ad42b30b042c70aec2b40afc2cc0b642e60be03190ca03300d283660e0438a0e483950e6038d0db835e0d643480ce03360d183660dd037b0e4c3af0f303e11000433114045a1160460119c455110843d111844e1110442115446a11c8472120049e12c44c513484d713644ca13144c613044b1128449f12c84bc13344e7141c52414cc54f15cc58916805af17005d117205bf17245db17a45f517e060c184c61718b06391924659, 45760),
    (298604, 0x100380138078025c08302cc0c8038c0f603e8113044012204b011a04c813204b01420538167059417e06381a407341d407681f907d020907e81ff08241fe07f01f5081021c07e821c08e825609702570a582990a902b60ac02ce0b102bb0b2c2af0b4c2be0b182dd0b582f70c043100cdc32f0d603660dac37f0dbc3860dc837a0e2036d0dac3780e1838c0dd83b10ef03cf0f7c3e6105c41a107c42b109844910c042310f042210d842010e4454110045711c0485128049013044c813204d713244d413444d013384bb133c4db13304ec138050c148052714d054d157c56d15cc58b16385a516c45ab173c5c317545e21828616182c62118b465019f0673, 45470),
    (289810, 0x1400b8041014006a02240a302dc0da03e8106048013104e0148055414b052814a04c8138050c1350510150053816105dc18e063419606e01ca07041c307941ec07941e90818211086822c094026309b42840a802a70aa42af0b202c00ab02a20aa82a40a1c2870a602a60a742aa0b1c2df0b983000c8c33b0d003520da83740da83750e1438f0e0c38e0e983ad0eb43b60f583dd0f6c3e40ff03fd0fb03e50fcc3eb0f643d30f983eb0fa03ed103041f10bc44811c048c12504ae131c4d213144d013904e013244c913544d613044c8136c4e913904ef13f8500142c51b146c515146452214b853c153856315b058216585aa16f85d217c4601182461b18b0639, 45207) ]
  | 149, 133 => []
  | 149, 134 => []
  | 149, 135 => []
  | 149, 136 => [ (285781, 0x6002e00e805001e00a403200ea044813004dc15605b418206601a406dc1b9071c1be07081cc072c1d407581eb07bc20007e81fe08001f4086021b089023308f423d08d823808d8246091025409b426d0a042880a542b40af02c90b5c2e40bbc2fc0c003000c082f70c2830d0c3c3240c943310cdc33c0d2c3540d703660df03890e4839e0eb83c50f343d80f903f10fdc3f9103840a1040417105042710a843c1128450114c45e119446211c045c118045610e843810bc43810c443c1100450115c45611d047d12744bd13584f3142451d14a0541154456015f85a1170c5de17c8600182c61918b865519946771a28683, 50778),
    (284759, 0x4007403a015806e01f409d03200ef0424129053816505f819206801a806981b307141c907081c007381d007341d107601e407981e207a41f107bc1f10800209083420e086422a08e823e091025d09b427d0a4429d0a9c2b60b102d00b782ea0ba82f00bec3030c2030c0c2c3140c8431f0c8832b0ccc3360ce03400d1c3520d643620dd837d0e1839a0ec43c00f283d80f983f91020410106041f109443311084461130453115c462119846911b4469119446111884521110447112044410f44401130456115c463120049712a44c8139c4f5141051a14d855615ac57816545b117145d817c460b188863b195466a1998657, 50547) ]
  | 149, 137 => [ (284468, 0x7802b014406101f809d03240fb042c13504fc17005f018b064c1a206a01b506c41a406c41a907381d707b41ec07a41e107d01f407ec20f07c820a07d41ef07fc1fa08402110898237097824e09f82870a542b80a7c2bf0b002d70b382d10b0c2d60bac2ea0c042f80c443140ca83320d003470d143550d0833f0d0c35a0d943660d2c35b0dec3930eec3bb0f283d90fac403106c40d107842a109043d10a443310e4443111845c113c46511e846f11ec4631198466117445b117844510d443610b845a116846811ac47a12704bc138c4fc146451f150053c159c577165c5b016fc5d31788607188064c190c66f1990675, 50528),
    (283809, 0x1c00b0078028014408402a80c803f0127054417305f418b068419f06741a606901b506b01a5069c1b406ec1cf07701e207a81df07541d6074c1c507481df07981fa08001fb081020b089024909b827c0a242830a342a40ae82e20be42f50bd82f70ba82e60ba42f30c443260c803190c603210cb033a0d103620d7c3450ce83250c6c3310d3036d0e243940e743a50ed43db0ffc411108842e10a041b106c41810ac44c117046f11c446411c446e11e0487123848311d8468118045f1138441111444d112044c111444e1194479125c4bf13604f7143852414c055615a457916445a116e05cd17705f5186c62d19446641a10689, 50298),
    (284353, 0xe00ac03e016007002680c803c011504ec159060019806b41aa068019706841a906c81b706dc1bd06b81b007101da076c1d9074c1d507281bd07001c607401ef0810216083c214089c239094426f0a242940a3c2990ae02cb0b882f70c103050c103050c303010c2c31a0c5c3240c943230c983280cf43480d3034c0d0032b0cac33f0d243600db03850e3c3990ed83cb0f8c3f21034419105c41c109842c10c844f11a447111b446a11e0475121048b122848011bc46b11c046911b846f118045a114044d113844d118048612704b413084d313b850214a055715ac58015f058916685b017405f7184c633194466119a065b, 50043) ]
  | 149, 138 => [ (286932, 0x6006c03f014005a02100a80374102045413b05a417d063c1a306a01dc07141ea07cc1f207bc1bd06e01a506b4184066819406c01ae06881dd079822808a82770a082a70a08281097824e08e421b08c821a08d022309902890b683040cac3640d943840d803670d4c3440c403040b702d70b4c2cb0bc83030ca83430da838f0ee83c20f383e00f903e70efc3a40ea03a90ea43a30e983af0f043d5103844a11b048b12184c5132c4ce12b048e12284771184442116043b116c429118445a118c46911f049d12bc4b912904ba12ec4d713944f2146c51a14d853915b058417105c617905fc1854630193065719e067d1a3469f, 50245),
    (283540, 0x9003c014007c037017c085029c0ce03f41210514161061c191067019b069419c066019606841a906a81ac06dc1c607201db07701e007801d607301cb07101c807441e6079c1f8081421d08b023d090c25e09c82850a542ad0b142db0b942e60ba02f00be03050c203090c203110c403160c8c3300d0033d0d043420d243420d0833d0cf83380d1834c0d743720e2439e0edc3bd0f603f01044415108441f109042b10c4434112045911a047511d847811f4485122448a124c48f122c47c11b846b118c457112044510f04461134468120049912bc4cf13bc5081480537154856115ac57d164c5b117205eb180c62518f065c19d067e, 50020),
    (284471, 0x150088027013405e01c409302fc0e8042413e056c1770640193069c1b506b01a306bc1a8065c19d06841aa07181c007201cd07341c607041c907141c706f81c9074c1d707f020f08902330924251096c26209d029c0aa42c10b482d10b9c2f80c1830f0c703120c483180c2830b0c3031a0ca43290cf834a0d483410cf83430cc43380d003450d3c35f0dd037c0e783a50f1c3e10f883f30fc4401104c42210b04401118444119446e11f048a121048c120c47b121c48c121048e125448c12144761198462119045a116846411a047912244aa13244e413f851614ac540153056115e059416885bf178c5fd1874631194c669198c673, 49770),
    (285276, 0x23005804700f406901ec08b02940c8039c137053418c06741a706bc1ab06781b506941b006701830644178068c1ac075c1e707801d0070019c06a41a307201c707581c607ac1eb08cc24e09d827709a4254095827c0a702c00b282cf0b8c2e70c4832c0cf83410c6c30d0bf83130c343180c6c32b0cd83410d543530d683380cbc32f0cd83510cfc34f0d2836a0e043b50f6c3f40fbc3d00f383da0fe842610a444c10dc4481120478124c4b2129049411f846611d447512204a512784b0125849b123047f11ec46b11c445d11bc468124048e13284d2140050f14ac538155054b15b857216485a917385eb18746321918658196c66f, 49508) ]
  | 149, 139 => [ (289375, 0x30033013c06902a00ff04bc17f06401850658191066419b06b01a406c8195064019e066c18c06441b406fc1ec088425309c82a20a4428e09f425e09a427009a025e099424408dc21d08441fa082022908cc2790b382f00c0c3240d1036d0d3032f0cf43170b782d50ba02eb0c243320cdc3530da03700dc83a50ec83cb0fbc4041040432112044210b03e20ed43890dd83660e343c00f8440f106c4321168468113447b12744a712d84bd13204b4128846e117045410dc42a10dc444110446b122c4ba13804f8146c53e14e454c15ec57815d45701610580160c59c170c5f1180c615191068e1ae06e91c4071a, 50267),
    (295515, 0x4804501640760234095024007e016004501dc0bf0444154062c199057c13505701b607841c0065017805f41a2081027a0a4824207601bc07f026f0b082cc0b1828f096825a0a242b60a8827509202470958264097425109902830a9c2c00ba83120bdc2e10c0c3330cbc2f40afc2b10b443120db43c70f803a90d483370db83bd0fa43e10f8c3db0fc443311f84ac122042f0f443b20f4c3f90fd03cd0f643f210244281184483112c41d10f0480126847910dc4000fc040711104a6137c4c6121047212e052415ac55e14ec50813b451f16045f1187c5f3165056415f45ce185c63e199065918e063d19e06a21aa4669189c608, 49955),
    (284191, 0x5802900dc031013807102a80ea049016506381af07341cd07141b806b01a4066418705b015b057418b06901bd079c20f08341fc07741bd066818e065c1ac06d41c407681f10848235096825809e82960a5428c0a782aa0af42e00c083220c8431a0c483090bf02fb0c002fe0bf43120cc03350d383770de03710da83510ccc3240c543130c943330d543750e503ad0f303c80f3c3ed1014406106842710a443310e8443113c46411c448311f0479120c47f122c4c1138c4ea13b44e112e8495119c44c10e04281064412106043e11d44a51350501149853814f4547152853314e454d15a459216dc5e2185c64419c06aa1b806e5, 49742),
    (282833, 0x8000000000700680240128091036411404d815b0574171060c19506641a606ac1b806fc1a806b01a006781b307441c206e81b1067c19c066819906601ab06fc1c507641d507401d8079c20d08cc24a09542760a0028e0a942c10b302dc0bbc2f80bf83050c3831e0cc03240c703210c803280c9c3270c643200c883190c683190cbc34f0dac3600d8034d0d003600e003950e743ae0ee83c30f903f21030421110445911bc46011044451118465121449712684a212944a6129c49f1244495128048e120c472114444b1130453116046d11d047f123c4a012f44d313e851014c053d156457816485a916f45cb177c61c192466d1a1069f, 49481),
    (283717, 0xa0049016c07502880b603500ec045815906141a6067c18605fc19e06c41c707741c1066c185063c1b106e81b2067c19606401a2068019c06c01b807041b4071c1e9079c1f9085822208f025709cc28b0a8c29b0a682ad0b9831f0c842fc0ba82f40c243360d443440cbc3130c043190c883420d1c3300c603180c703280cb833f0d543490d0434a0d643890e6438b0e703ab0f403f10ff0403102040910c045b11b8478118c44a117c48612904a4129449e123849212404a412c84b312a0478115845f11f8491120c47f11dc462118849c12fc4ca13344ce13f05261510553154856716545c11794611187061c18dc64c19bc679, 49244),
    (285059, 0x8000002402600c003c01fc0b9034810d04dc13205a018706481a206801c106d41ae06d01a406cc1ae06e81ce071419d05e818905ec19406ac19d06941a906e01b207281e4077c207085421808a423309342750ac02c30b282d30b502f30be43020c503210c8c3270cc03330cd03330d0c3560cf83300c403030c4c31c0cb43220ca43400ce03360d5c35b0d583770e283850e583960eb43d90ff442310a443410c443e118c450119448b11fc47f1238495122049c12b84c0130c4a11250480122c494123849f1258495123047c11d847b122849212cc4ca13284db13a450514e056215c458016545ac172c5d9183063818fc66b19f0678, 49007) ]
  | 149, 140 => [ (299961, 0x7403a018409e026408502100800228091020407501f40a503c014606001a407101ed088023b08dc244099c27d0a902b80af42d40b502ed0b782c10ad02950a6c2a00ac82ae0a5427d09f028009c42820a24279096423308ec2500978255090824309782910b3c2f70c142f60c403550e1438a0e643a30f6c416109c43f119848f11fc46511cc47e1218489123447d1190467121c47f110042f10a443710c840610003d70e803a20ef83b60e2038f0f283fa0fe040310d046411d449d13384ea141c52915e85b116b05af17406051830602186c64a197466f1a546ab1af86b61ac86a419a863b1908650191862d18345fa, 49749),
    (286633, 0x3402c011c0350118062018806f02d80c903cc14d059c16f05fc19a061c1ad063816f051412f04cc165063419006981a907341f508c4248087421d08341d307e422e085820908b81e0076c1df07c021309682660a8c2b50aa82fc0ccc3320c902fe0ae827509ac2890a942b80b9c3130c8c3380dd43850dc03810da835a0d9438d0e383650d783730cd43450d343580d983b30f28411106c42a110c46e10e843110a03e60eb03e710103f810fc46511844681200474121848e12ec4f3138c4c712c449512304a1126c46b110c429114046c129c4f31414515150c57015c458415f8577154053d158857e16945d31834606191467e1a646b5, 49443),
    (286763, 0x8c05e02480c703ac11004c81350540163060019b06941c707441cf07481c807101ae063017705c816f05d818706981be07381da082021a0864215085c21107941d607701de07c821f09ac29d0aa42d10c143250c903240c802f80b642d80b742cf0b0c2e00c283080c103340d8c37a0dfc38b0e183560cd03390cd03210c6033b0d8835b0db83a60f443e00f903fe10003f10fd44101088418104040b10003fd10a045e120049012684aa12d04ba131c4c612f04aa126849912204851234490123c490123c4a612b04be13144c5131c4c313104da13bc51414f056a165c5b016ec5dc17b860f18c065919f86931a4c696, 49237),
    (283922, 0xb005c03401ac0b2039c11c04cc14305a816a065019906fc1b206f01a0068c19c06781bd06f81c4069c1c1066c1af066819006641a406ac1c106e81b907001b707601f8080422b090c250095425c0a5c2b00b502dd0b802de0b682ed0bd82ff0be030b0bec3170ca033d0d4032a0cb430f0c143100ce03250cc83200cc834b0d3837f0de436c0da037c0df03870e703cd0f383ea0fe83fa104842210cc43f111045911dc46911ec467119c464120048e12d049d129849212184a012744b912c44a811fc47a117c47911cc47711e847812504a613784e913f850f149053d156857716345a916805d2177862019486761a4c6a2, 48974),
    (285013, 0x1c00000000000000000000402000f806902300aa03a0128055417506181a306c41b506c419a06681a3067019606b81b606dc1c706d41a706a019c06241900624196063c1a607281df07a81f207b41eb089c23108e8269098c2680a402af0b403010bf43010bb02de0bd430e0c903380ce03360cfc3330d003360d003290c8c30a0bf831c0cb83380ce03380d0c35f0d6c3810d983650de83860e983c40fa04051054435108041710e4448116c46911a847b120847a12284ae12984a6124c4821210485122849f12a449f12e04b112a04a7125847d11d447011f849712804ba1378503149453a150455515b0577165c5a416e45e7184063d197867c1a7869f, 48760),
    (284617, 0x1c000002802c010c06602300bb03840ff04a815a05d818506441a4068019b06ac1b206ec1b2069c1b606b41a306c01a4066c18c06481a0065819606ac1ad06c01c007681e207401f70884215089024709982760a002aa0b0c2cb0b602f10c203170c503170cac33e0cec3310cf434c0cd432e0ce03340c8c3150c903260c643120c8432d0cb43320d2c3510d3c3630e0c3970e703ab0f6c3e90fcc41110a04391100451119846911b847411fc490125048c122c4991268492124049912284861254493124849512704a012584971274498125849f12ac4af13144e6140851714c0546157c57316385b017245de17f461718d4653198467a, 48529) ]
  | 149, 141 => [ (296456, 0xd004401f008003900c004400fc05b019408201fc08f027c0be03a40fe047c13805d819c07481ea084c230095c2720a0828d0a402b10adc2b80a942910a142870a402900a4026e09d42830a6029009ec26a098025809482590918241091824e095826009a026f0a182810a942b00b442d50bf43050cc435e0dfc3b30f583f9105044f112445c11544591154480120847911d846f120c48a12444681174442111843910984130ffc3f00fa03f10f6c3d70edc3b90f243cf0f503e20fbc40110bc44d11ec49e13184f5147c53a156857c165c5b617105db17e4608188463a195c66219f86751a2067f1a1c668196863918b861b1860611, 49578),
    (295868, 0x20048020005c03000fc05801a807c0294097023009d027c0b003200ee040c11504bc157064c1b007541f4080022809382790a482a40b042b50a6c28f0a3c27809d826408c821f088823509c4269090425809b82910ad42cc0a4c28d0a7029509f426408b422b09082580a302900a682ad0bbc3130d6c3600cf434f0eb03dd10944210fa03ea111c45d116844c10103fa11a448f11b446e115845c11e8480119445610f443510dc425101c3f80f683d00f5c3da0f4c3d90fd840d10c844a11b448211e847e122c48c12684ae132c4eb142054115cc5ad1774605188062a190c649195865518ec636186c615187c61c1890642192464b196065f, 49227),
    (286445, 0x1401700680380100074020c0ab033c0f6041412e053417006181b006c81b806bc1a306981a00684183064c16305cc170060c1a106e41c307641e7077020a08241fb07ec1d7076c1fb083022f0930252098428a0a882db0b882dd0b702cd0b282d60bf03010c482fd0bec2e50b8c2df0be43030c8433b0d643710e2038a0dc436a0cf43340ce03540d5037f0df038d0e9c3b40f383e70fc84001080409106c40e104c40910583ff100c415104845311f84a312ec4c612f04c012fc4b913144a9124049b12284ab12c44b512e44c012f04be13344c013404bf13244c013304e4147052d1558571167c5c517d461818d0647197866c19dc671, 48979),
    (284133, 0x3301cc062018807d02540c403b812705101600628170060c18d063c1a70610179057c171067419406781a6069c19e06dc1c307281da07141ca06741b406c41b407081bd07b820c08dc2580a142a80aac2a90ac829209f428409f829f0b182ea0c7832c0cc43290d0832f0c9833f0c9432e0bf83040bec3050cb03310d283540d7c3530db83760dc03910df838b0df43a20e883850ef43c40f9c40d109443e116445c11a0462113844610cc450112045e123849f12b049812a84ac12804ae12b44bd12b04b3124c48f121c48c128c48e12ac49712a44b9135050d147c54714a452b14e854c162459a177c5f91818622189463419b06a6, 48729),
    (283292, 0x19009c052020c0bc03bc11604e015c06241a006c01ad067419e066419c066c19706ac1af06dc1bd06d01a4066018c05f81930630183068c19806a01c507701e6080020e081421f0884235095826a0a1c2960acc2c20b882f10c0c3180c7432c0cc432f0ce032d0cd83350cf43390ce032f0c803200c5031e0c8c3200c743220c503220c703350d0c35d0de03950ec03c50f7c3eb0ffc41a105843110d4430112445111a447c126849a127849e120048b11c846b11cc47711ec490127849f12f84cc13004bb12b048911e8464116445f12104a3130c4eb140051614c4552155c56015c0568161c5b1177c609191c66e1a446aa, 48496),
    (283881, 0xd009c03501a008a027c0d0040410b050416e063418c062c18906841b907381bc064019506681b806c81a9062019206541b206a819d061c19e06e41c406d81b206f01d80830216086021408c824a09e827d0a582980adc2d60ba82e20be03170cb43410cdc3260ca033d0d1434f0ce03340c443210cb833b0c7c3160c283250cac3260ca03290ccc3560dac3670df43920f143cf0f803e9100c416110c447111c442118c47b120c486122c481120449b124848811d0480122c49d122848711d448c12604af12a0495120c49612944ad12c04a112944ba13444db142451d14d4545158c57316345a717705fd1810616189064419bc682, 48297),
    (284732, 0x7c035013c07802440be03840fb04c814b058c188063019b069c1aa07041cf06f01ab06981a106b41a906a41b0067419806ac1b106b01af06901ac06d01ad07481e507481f8084820808b425a09842730a002940a982c40bcc2f30bc031e0c7032b0d243530ce43420cf83430d0c3300cd83390ca03190cc431e0c343210cbc31a0c6831c0cd03350d8c3710de43890e943ba0fa43ff102041f108043b117046811dc483122447a12184a41244484125c48a11a447a123047d121c48211f447d1210495124c48f12304a2128c4b312f84bb13044c413304ed141c50f14c8542158c58116485bc17505e91804618188c63c1924661, 48062) ]
  | 149, 142 => [ (294866, 0x1e00b403a00fc04f0160067020008f024c0a303280d803a8100044813305a418106501b8078c1fc081821f08f82390904249090c2550960243090824f090c23f095c26809e827b09cc27f0aac2c30af02ab0b082d30aec2b50ad82a20a202750974261095c24d097826e09ec2920adc2cf0bec3220d303780e683b70f9440b107c430111045d114845511bc46c1170457110443c1128428102441110443f60fd83f00f903d80f503e10f9c3ec0fd4405105c43a111445611c847211e448412504a913044c313184d813c4505145c52b150855c15d059f16ec5c417445e917f8614186463018ec656198065c194065919786551994664, 49420),
    (295404, 0x8022010c05b021409c02e40d103bc11d050815005d819806f01d00794202083820f082020607e81ef07781c606b41a406a01b207141d407e421408ac25209c42970a842a10ae42dd0b9c2d90b782e50b9c2df0b842e40b7c2bf0ac42c50ab829c0a702a20a782a70adc2c60b642e50bf83210cf035b0df43ba0fac41510f846011d0483122448211cc45710ac42c109c3f00f3c3cd0f003b70f043bd0ef03c20f243e4102840e1074446114446b125c4af12e84cd13a44f514045081438522149451e1488530148451214004f813b04dd13784e91430526151858116fc5ec188064f19c86a11b0c6c61b586e21b2c6d2, 49108),
    (289108, 0x11013809a01e007c03440ed044413605b01cd07541c207dc1e106cc1bc066819405e017105e817705a414d053819f06e81c807f81fd087420e07a820907c41ea084c22d09102690a2429f097028c0b2c2bb0b8c2be0b9830d0b8c2e80bd03150c742e80b942fb0c303120b8c3060cf033c0dac3740d583700e183720d703540e0436f0cf434b0dc03cd0f503ce1064434112c43a101441510383fa0fac3f110443fe0ff84211010442120c485127848612d44d112d04c913484e813c04e5144851d13ac4f413584ce13bc4aa12b44d613204be13244d7141c4e91420546153856a16005c5184461219586ae1b186eb1bc46b8, 48750),
    (286650, 0x6009c03e017409102fc0c803dc1140484125050415605f419d07481e607381a105ec15004cc147059818306341af06e41db07801eb07681e407081c007181c806e81c5073c1fb08ec2820b002cf0b302b70a6427d09f026e09b42720a5c2c40bdc32e0d5c35e0d583510d4c3410cac3160c102f00bdc30d0cbc3490d6c3700de83780db03720d9c3590d6437a0e383b10f243ec0fc83e50f843f9101c40f10c043f1114445116846511f047c122047511b445c116845a11a446c12304bc13a452214c452814204d6128848511c4482121c49212a44d313e851f14d455415345531580567157c573161859d16ec60419486951b286ea, 48472),
    (287238, 0x7005802c011406d025c0ba039410e04dc16c06281ad07441d7076c1d706f81af065817f05b8163058416805c417d064c1bf07341e307c41fa07e81e807401dc07601ce07741f2084c23a097c2790aa82be0ae42d30b802cd0acc2af0ad82c50b302ea0c8434f0da037c0e903ab0e183550cf43200bb82d50b582e60c143200d1838b0ea83a10e9c3a80e1c3640d283450d6c3730e5c3e510c446112384b513404bd124046d11084190fec3f9103443f11c44a313584ff13f84f413904b1124c46c114c45811b048713044ec145c53414fc52e14584e812f0497121848d12fc4f715345a717e463919a867a1a0866c195463a18ac621, 48269),
    (284633, 0x60030029016409f032c0df03340df041813405bc18b06701b7074c1d407181a30640196063417c05c016d05d819607341e807d01d5069818f06641a606b41b506e01d007b420608c025a09d427909dc267094824f09502860b143080c883420d203490d083420ce43300c282e70b8c3070ce836f0e2c3810dbc3490c842f50bb82dc0b902fe0cd03660e343960ec43d10f883dc0f2c3ab0e7c3b70fc443311d0497127c4ab12dc4af12344681110450114c458116846d11f04aa13404e913784b511e8453115446a11d849512b04c613a44f7142851214144e113184a212d04e314c857716d45e9181462618f063a18b0620187462f, 48057),
    (285854, 0xd00bc053018c079028c0ce03b410b04d415e05b818406901ba07081bc06fc1c806cc1a106901a706981a306881b406cc1b506e01b806c01b306c81b406e01c4076c1f107bc1f7082c22308fc25509ac27d0a2029f0ae82de0be42f50c2032a0ca432e0d283510d343470d1c3490ce83330cf03330ca032b0c983210c8c3210ca432d0ca03280cd834d0d8036c0e183a50ed83d30fd440d107042510d445911ac4721204490125c49912804ad12584821220477119446f11d047d11f047c122c48b122c492126049b129c4a712c84c013244cf13644e613dc4f8141052a154055b15bc59416f85d517b4604186c62418c86421954659, 47847),
    (286975, 0x7007002f011806102280ad03580f6046c14405a418606781b606f41c507501dc07701d1070c1bc06e01ae06d41c207041b806cc1b106c81b006a81b206d81b706e01c407601e607f4216089c23609442710a302a20b102dd0bd03050c5432f0d1434b0d583600d6c3550d4c3520d4c3450cf43360ca031e0c7c3200c7431a0c503130c603210cb03450d503610dc43910eb03cb0fa44081080432112445d11e048c12684a512c04ab12a44ac12a049a125048911dc46f11a447311d046911b047411d847411e048a12944b112e04bd13144c613344e113d850a1460539154057216345ae17185d5179c5f8185462118d463d193c656, 47629) ]
  | 149, 143 => [ (289937, 0x48005008801b00000000000000004001f0100033010808702980ba03c011304d0155063c1bc07301dc07c41f7082022307e41f107c421508bc24c09bc2980abc2ba0b302990a3825d095025809c02900a682900a2028509e427c094823f08802000870218090826409dc2880a542980a402ab0aac2cd0b702ff0c8034b0e203c00f6c3d90fa03cb0f783ed103442d10e446111d8493129c4b61230482110c42c10783fb104c41310544040fb83df0ef03ae0e703a00e3c3a70eb03ca101843c117446311fc48d12844a012d84a912e04de13a050f14ec552156456916045af16c85d617645cc177c5f717f4608181861e18dc64e19b468519e466b, 49143),
    (295083, 0x170040000000001600e805d019805f02700be02c80bb043c0fe03a413805c016506241c306cc1c707c820207d42150884223089822b087822607e020308f823508d027209d825509f029909a82660ab029b09a428f0af02910b042e20b7c2cb0bc02f20a6028d0a1028409c42940b942de0c3033a0cd83430d1c35c0cf035a0de83a10f803f910b044d108042a111043f0ff441a10c43fc112046a114443f11c44360f904010fbc3b10f543f30f7c3dc10b0437106c439112845c11dc49b12a44bb127c4c8134c4cb137c51e1434501148055114dc52c1558554154056316ac5a316cc5d1181c60518d4668194c6541a306aa19fc67a19e0689, 48818),
    (291780, 0xf00ac04c01d009e030c0d403b0118052c155055c17c06b01ab062019207141d4068018d06ac1d207281be07181d0072c1d207b01f50818218089420f083c236098c26308f423f094425d09882900b0c2d00b482e20bf42df0ad82b20b402d60adc2c80be03000b7c2d00ba83100c703320da83740d603460d243670e0c3a70f403cf0f203cf0fec3fd0fb83f8106443810c442e10d8431105c42210d8432107440c104c3fa0f443d2101c4311114464123849e12344a2132c4d813644dd13e44f613804f0148451a13d84fb148852913f84eb143051b13c44ef149856515c457416b85ff188062b197869c1ae46b11adc6d4, 48526),
    (287024, 0x1000c4027003402e00c0016008c02a00f406e02440b203640fa04d416105fc1b007201d307a81f107c81f3073819c05f8150048811904440fc0408127057419706d01f408ac2440a042bd0b342d60b282bb0ab428709e4269092022b08481fb082420e0890248098c2930b042d70bc83250d603810e403a60f103c80ed03b70eac37f0d483220c202fe0b942d00b402bf0b343140d403910f7841c112046612184be130c49c128c48a115043910784060fd83d60f483d40f403e80ff441210e045b11f44a612fc4ed146c53614f4540150053a14b852014104d912fc4ba126447211f848c121849a133c50d151456916745cd17e0634194c6711a3467f1a406b2, 48246),
    (285190, 0x40018007004003601980a8038c122059019906b01b207581e707941d607541c9069418205a0154050813004a4146059c18106581ab06f81c407681f2083821c0870225089823708c0243092c262099c27d09e027b09fc27e0a1c2990adc2c60b5c2e90c543390d7036f0e0038f0e2837c0dc03670d283290c303090c403060c3431c0c9c3260cbc3330d343600db83800e743b80f603fb10b045911f048d125848a12384731170444110c43a10c042510b0446113445f11f84a612c44b512c84cf13904e213744e013e04fc13c84ee139c4d3129848a122449612704b013244e5143c53e15cc59e1770615190065519d06911a60697, 48052),
    (283789, 0xe007c038015807c02980cb03e812c058018106801ae07001ba06e01ab066c190061018105fc18f064419a06581a906b81ac06801a1067c1a106a01b4071c1dd07e0208085421e088022208b823c093825c09d82920ac42c90b8c2f70c2c3150c7c3260cc43370ce433c0d003470d183490d1834b0ce832e0c6c3180c4c3130c483180c783280cd43450d7836e0dfc38c0ea03c10f883f710744381128456118c47111f0486123448e120847b11cc47011cc47611c446c11bc47911d847d121049412704ac12b44b9130c4cd13204c012e84b712e04b913244d313844e914205251548574164c5b0173c5f1184462f192065e197865f, 47810),
    (286404, 0x8009006c02e00e405702000b603700ff04b8160060419906cc1be07001be070c1bd06c81a306a81af06901a706d41b706d81b606e01b106801a306ec1c306f41d007901e807981e307e8202083c22d09502770a2c2aa0b342e00ba82f10c5431f0ca43340d3435e0d3c3540d743570cf43350d003360ca03230ca832f0c4031a0c943290ca83290cf83460d143550db83920e583c10f94405106842c1140462119c474122849812784b112fc4ba1290491122c475118045b119046f11a4471121048a121848a125449d12844ad13244cf13204ce13744e813b44f71414512149854115b058e16bc5cf17c860c188462f190064f192c642, 47618),
    (288438, 0x1200780370158066020c0b6037010804c015a05ec19606e01cc07941ea07a81d607501de07301cf070c1c106e81cd07541d407201b106a019e06801b306f41c107281c007341e70814212089022f09142700a642cd0bb43010c403230cf03550d8c3620d9835b0d7c35f0d803620d5c34b0cd43360c883200c783150c203090c2c3210c943320cfc3440d643650e0c3960ed43cd0fbc41b10e845a11b0480127c4b413004c413104b812d04b512b44a2123c47811c446811a046e11ac45f1150451114847712304a612b84be13044c813444d5138c4e313e4511150456b16245a317005d417745f1180c60f186462518e86561974666, 47434),
    (291103, 0x40020011005c02f012405e01cc08902f40f00438128052c17406481a607181e307e8205084421f087c21a082c205079c1de07301c406d81ad06a81b706ec1ac06941a306a81ba07381dc07a81f1082422a094c26e0a442b90b5c2eb0c503480d843600d8c3750e183850e0c3880dfc3670d843590d483420cbc31f0c403090c1c30a0c083040c243200ca03330d1c3670df03950ee03e4100441110e446f12484a012c04c613544d713544d8132c4bb127c495127449d124447a118c457117c45e1174454118c46411bc46b11c848d12684a912e04e5142852b14f855e15e459216645b017105d617c061518c863d191063e191c63e18dc635, 47219) ]
  | 149, 144 => [ (0, 0, 0),
    (296670, 0x2801400c004d019406e023c0b002dc0cc037c0ea03780e204001170478130055c170061819e07141df07ac20c088022c0844222087c225086422308d42370938248098c26c09d82800a7c2a50a802a90ad02c10a682930a5029c09fc27c0a1c2840a1028d0b042c20b342dd0c383180c9c3350d343620d5c36e0db838c0df83940e8c3b10ee43cb100c40c106c42211384581180461118845510ec43d10b842b10104020ff03fa0fd03ee101841a1080423113045f11cc4751238497124849712b04b9126c4aa13184e713d851414e4543153455e15d458116405ab171c5d2176c5ee17e460d1870637194066319b466419646531954643, 48606),
    (296187, 0x4000000000000000000000000000000000000000000008403d01d40bf03a811e055c18906bc1cc07341e0078c1ce07681d607001a206481a007041cd079c1fe082821508402280904235089c23608e022b08c022d08e823809182620a082a20b343040c5c3290cec34a0cfc32a0c803080b802bf0ad829c0a402910a602b90ae42c80bec32d0d4c3940ee43d3102442510dc4431168462111441c107c4161018412107843310b0424110044910e443110c441210143fa0fd03f40f9c3e60fa03fc105444011ac49413144fc14c855115b459616a859d160c5631500532143850d14244f413784ea13dc50f14ac54715fc5b2179861819246791a9c6dc1c6c7551dbc78a, 48365),
    (293901, 0x1b011006d024809c022c07e02600d3041c113044c1170490125049c140052413204a414c060c198060817806601d6089424608681d706ac1c9089025b095824108601f7083c24a0a54292098c253098c2850afc2ee0c002f60a64234081021e09842b40ba82eb0b2c2950aa42f50d5c39d0ed438d0d783500d4c3560d0435f0e6c3a20e0c36b0d5435f0e5c3f0114445910883cd0e6c3e4115c47d119c4330f683c40fa443212204a511e843d10003eb1058433116048a128449c122c47e129c4d413104b0126048912f04ed141051814044f61484544158857a15e8583161059016d45b2166c5ab172c5e617fc6061810608185063119ac6a0, 47979),
    (289563, 0x110124054018c065023c063019c09901d40da0308119046414c066016706d017a06e01780628173050419a0580174066c184059c18a05a81aa07281fc085c214097c24f0a582610a102760978265088824107e023b084822b09742700a4c28d0b442c50bc43170c103230c9832c0c382f30c342f40cb03150bf43680cc03750ed43740f0c3b00e103650e6438b0db03900d603ab0dec3c20ee83c810083f510d843e116847b11ec48411f0480120845c1190411111c4460ff443b107045e110c45811f8488136c4d014145191474538150051914d050a13844da13584c8137c51e13f4554155458a160c59116f05a917fc5d6181461f194864b19146b8, 47717),
    (285519, 0xf00ac04f01f40b603a0113051817706881d207d01fc07d01dc06f01b0066c18805f015004cc12e04cc15005f0188066c1b006e01eb0878238090422c087021508a422c08ec221080c2050864248099027a09f428c0a842e70c6432f0cbc3170c9433c0d743670d843310c6c31a0cc435c0d743540ce03320cc434e0d683560cf43170c683200cf434b0d643540d8c3890f2840f10a844a1158475127c4cf137c4d712c048211c845e118444a10b8413103841510d045b118c47612404aa13504f6142c51614304fc13f84f113804d312d449f125c49b12c44c8138850614ac55316285b8178860918a064519706711a0468a, 47597),
    (286820, 0x600000000000000005000f00a005001bc0b3039411f0588175067c1c607501f207941d607441b406d01b407181c806bc1ad06901a206981a406e81b206a01c507701f007b41ed07d81e307341e607e01f6084820c08b823b09802b50b9c3130c9c32a0cdc34b0d7c3910e3037c0da434a0d3432e0cb432d0c843280c783280ce032a0c943250c7832c0ca03360d043240c5031a0cf43750e643c20fdc40110a845812384b8130c4e013bc4db13204b51258487118046811b044d1180457116444a10f845d11a0471122848b126c4ae13144d813744d513184c713344ce13844ee1400522150c57016985b817445ec17e461918dc63d1970655191c657, 47389),
    (290393, 0x10014014006c02400c005a02000a002d80df044c138056417606841bb07401de07f020f083c20e085420d07e81ec079c1dd07041a606901a906a419906841b5070c1c3075c1d507541c207201e4082823f09702830a382ae0af02e00c2c3370d4c35e0dc43800e4838f0e343840dfc3670d883580d283290c203080c603300ca832e0c643010bc42f70c5c3240cd43440de439b0ef03d50fe042010d845f122c4bb13104c413104c1132c4cd136c4c912d048d11d047311ec48211e446911a046c1194466118c46b118846d11e4491129c4b3130c4d813e050214a0549158c56c16205ac17345e817d8606186862618b4637192c647190863e, 47209),
    (291725, 0x38008000000100000020000009002404001e009f034c0f704e8162062c18e06b41d7079c1e607ec20f0824214086421708a023a08b420807901be066418305e4190066c19707201e007ac1ec07b81df07941e907601f2081c23809b02b30be83310da03930ee03af0ed03b40e503770db03730d6434e0d083360c9831f0c9c3150c1c3040c283230cec3380cbc33d0d0c33f0d083440d603600df03c30ff843a12104c313644fa146851313fc4ce12f84a21278498126c4a11244495121c48f11e445d112c44510f041b108042d111046512684bc13384e813ec4ff1408520150055d15f85a017245f217bc621189c6331908651194464c18e063218e063b, 46948),
    (295751, 0x4401900e404101140460140050020809402940c303b40e503fc119047814904e016005f81ad070c1e4077021b0824214088c24a087821d08141f707d81d706e01ba07001a806f41c1076c1f807ec21908e024c0a082790a3429c0ae02ab0b202ca0b983070bf03030cec34c0d7036c0dd43880e183730dfc37a0dd03620d403480d2c3330c943210c3832e0c843470cec37f0dd43aa0f043eb10a443210e444811d446311dc47311ec47b11d847c120c49912604ab12604b212e04ae12dc49f1268493128c45c123846611e845a11b447612844c112f8505143453914d056016045a916645bf177c5e117bc5f417d062d184862618f865c1930645188c62a, 46589) ]
  | 149, 145 => [ (289036, 0x19007803200b002d0108033019c06d023c0b302b40d503400f8045412b057816706381ac06fc1eb0814228090c25d09d427109c42550948251093427509a828409d827009e826c0a202890a6028b0a00273093823b087c20f084020f087823008e024709382710a142b70b742ef0c402fb0c283050c0c31f0ccc3510db038d0ea43d20fd841b113847012604b812e04b91268477118043a110042610804090fa83f40f683f61004410108c41e108840f10003e10f543c40f043cf0f403d80fa03f310a844d12304e11420554157c57615f0570163058916a45a5167c5a716505a0165c5a016bc5c717cc60e18dc649196c67b19f4692, 48736),
    (0, 0, 0),
    (300573, 0x1000a0000000000000000000000000000002c01900a0040013806401f409702d00e10400120053415905a019006c01c507801ea07b41f807cc1f80840210086c23408c4228087421b0878233094824d0960250090424f09c828c0a842b30ad02c10b0c2bc0b402de0b8c2ef0bc02d30afc2c50b442ec0c142f60b8c2d10aec2ce0bc83180cac33c0d1c3530e003a80f5840b10c443c1130456116847a124c4961214464110443610bc439111444e111c432107c402100440b10184030fe83e90f843f61010426116047f12a44d413e451414d455715b4585162c57815b455d152855415785561550556156056e16245a317485fa188064519d86911aa86cb1b646ed1c10707, 48121),
    (297296, 0x26015407c02380aa02e80e203e411a03dc0d402dc0c302e00b4028c0a60338108052c18706d41b8079c1ff081c1df0724194063c177060819806dc1c508282400a0c2c30bb031c0c482f90b902d50aa028e08dc20307581f5083824909282720a682e00c8c3460d3033e0ca83150c382d70b2c2bd0b642da0c0431a0d143750f0c40310e042910c043310984060f843c40e8c3840da837d0e743d20ffc43110bc45911bc4b413144aa11ec46310e443a108c4070fd43e20fdc426112c46012504af13a451014b0522149050f14604f213a84e213d44f8144c51a148854615a859c17205f2181065019a067e19d4672195064118785fc172c597160857d, 47695),
    (296931, 0x1900e8071027c0d903f8114046c11c042c10003b40dd03700e8040c120051815705d4185065c19c067c198063418a062818f06881c3078821408d825909d02860a682ab0ad82b40ab42a50a7828709e0261098026609c827e0a182890a542a00aa42af0af42d30b943030c583250c903240c8c32c0cd03430d643790e603ab0f183c90f5c3de0fa83ef0fd03f00f803d40f083b70ebc3ba0f3c401109844c118c47311e447711c445c112043710a041a105c40c106c4301140478126c4b913544ed13ec4fd13f04fc13d04f713d4504146c535154056d15fc58d165c5991678592163858616585a917345ed184c62e191c6521944645190462e, 47493),
    (288829, 0x4802e0150060020c0ac036c100043812d04fc16005a417f061c17b0604176060c188063c18f063c1a2066c19c06601b207201d407501c507501bc07481ea0864237092825a097426b0958252092c25f098026a09c827c0a702a90ad02c90b582c30b142c90b783120cc83560ddc3880dbc3720de43660dd43520d2832e0cb432e0cb83520da03750dec37b0d9c3820e243b30fb440d10cc4341138456118045c116845d114844c10e04531160480126448d12344641148442113c463121049212904b812fc4cd13284e7140c50e145850213ec502140c51214a4529149051f149453b1528570167c5d117cc606185c638194c6701a3c683, 47278),
    (288263, 0x2c01900e006502540dc048c16506981dc07fc22308ac22d087c1f3074c1bc068c1980648192065c19e06e01c907481d207241ce07081a006781a506a81c4072c1e4081422b095c27e09e02a50af42cc0b342c10af42d00b482de0be02ff0c883480de43a80ef83d00f783da0f403aa0db43480c602e30b1c2a00a482940a8c2c70bd83110d1436e0e7c3d10fb4403107c421110444c1168478122c48b12bc4c613844ee13604cb12d84a1124c477111c42a105842310b0438114c471123c4a312e04d313684da139c4d9131c4be12bc4b713284d513e451e150057216845cd17d461718bc644193464a192864c191c64c, 47171),
    (291114, 0x4000400800a002000dc034010005f01d809d030c0ec042c132058018f06941d407501ef082822408e824108f822608a020d08201e307181a1061417705c417305f018606241ae070c1f2081c21908a022b090425409bc2790a1c2910ad82da0c0432c0d043630dc038a0e803ac0e8839d0e1837a0dcc3620d803450cd031b0c5c3100c482fa0bcc2df0b802f10c0431f0cc03540dd03b30f944271118473123049f12f84c113344be12c449e128c49e129c4a0126c49d12504a712ac4a8124c48011b0467118045511444401124448119c48412584b213244de13fc52e154857a16105a416dc5db17f0610185861e188c62618d463418fc63518b4622, 47002),
    (293813, 0x12006001f009803b012006001b00750208084025c0b0030c0c303a00fd045c139055818906a81c7075c1f007d420b089023e090c23d08ec21407e81d707081a5063417805fc19206441b407501fc088023908f0250094826509f028b0aa82b30b682dd0bbc2fb0bf03150c943450d283560dc838b0e883af0ebc3a00e0836c0d743370c803120c082f90bac2ee0be030e0ca43640e2039f0f143df0fe842310dc458119047b123c49e127c4861224488121c47c11bc47a12244a112f04cb13504cb12cc4a9122047e11bc45d1178459116846311e048f12c84c813b0501147053f156458416805ce17a05fd17d05fd180c608187061b189860c183c612189862e, 46637),
    (296898, 0x1400ac06202740d803d80ed03500ba02d40bf03340da039c0f8045812804e414a054c17506781cd07e021c08b023808f423908d821a08001de070c1a906ac1a806c41c307581fa085c23f095026009e02950aac2c60b2c2c10ae02a80ad02b50adc2c20b102dd0bf43160cb83420d683840e583b10edc39c0e403740da835b0d243380c9c3150c8431f0cc03560db43a00f143f5106c42f1104454116446c11dc47111a444a110c43910f044a112044c117c477123c4aa12e04ca134c4e613d04e413404a8123447d1200481121c49512a84ca13a050714a0542154c57616405b017345de17d45fb17ec5fd180860117b05d517685f4187865319e0696, 46342),
    (296538, 0x23014808f02600ad02100b003000f8045010603d40cc040c10504fc133048011e050416f06781bc061c18e06b81e208c423908841e3075c1c307e820f086020507341c306e020908d426e0984259093c2630ab02cc0b482b50a8c2990b042e60af42c30a242ba0b983260cc83250c1c30b0d5c3750f0c39e0dec3500d0c3580db838d0dd83690cc433a0d683820f1c3c70f7c3ba0fe03fd111845010d4425107044a1150465107c40f0fd442711fc4871248458112c46212ec4ec14084ee12784aa120c4c913444e712f84a9124c497137c4f8148c515147451f154c57515a458d15a05a017005ee17dc5cb16f859c17885ec190c62218e062518e8656, 46002) ]
  | 149, 146 => [ (305026, 0x1200d408802c00b9025807302180ab02e811003740dd01d8087031c12d051c170056813b048012e04c416106a41cb0790198058019f082c2440a3c25708041d6073823c09b428309f42b10a8c2b20a342d10c183410d2c2fc0af82b60b843310d043390d7431c0c703360e043ad0ea83500dec3860eec3b60ed03780e083940f983e30f583840dac37b0e483a30e3036f0ee43d20f0437b0d5c3a7102c4130f643a20ca03950f4c45b11f449b1158476113c48212b44fb13d851813384b5128851715d859f16d856915bc5351574576172859616a858c16b45b417e85fb186860b182464b1894627186461e18f462f19c46711a7c6811a5c6ae, 49256),
    (290430, 0x2b00a801001d00a102a40d3044412d049816a065018404a410a03b80df040413605dc16e06e820307fc1cb07641e7079021508401ee06d019105f0162057015f04d013806a022809902b60d2c3a20e4838d0f043740b6028b0a7029808442090a942fd0b542fd0dc03840cdc3070d3837c0d0c3350d9438d0da83140c583220c142c70b5832d0da437b0e844241140457115444a10b03c20e003ba0fa43b60efc42211b047212c453715404e013584eb125840f0f543f2100840910ac4220ffc42311c4497137851b14e855e16145ae169057515e85b217245c6175c5a615d058e177c5e917bc62918185fa17d05e81734590167459f, 48983),
    (288406, 0xb405301fc0b50348101047814d06001b407a8204083c1fc077c1a606881c306741a305a8143048810303ec1060478140057016a05a815a055019f07401e007d820f08a823d08f025509a82a60b002f60cb42fe0c143300db837c0df838b0e783a50e543940d8c3210cf035f0d002fb0ba82b90a7429809c024f09482850b402fe0c1c3060ca036c0ee03de0fcc41e10c4449113844e10c842811bc48f120045910e843a10c843e10f845711b447711e046310a040910ac445117845d115444c1118439113c46d12644d313cc502141451a153859b17445f6187c63018f062f1868612187c60417c85c1159052f13f44ef137c4d4, 48862),
    (278704, 0x500700000000006000001e00c004d023809e0404104048c14305481a506c81cc07c81f608ac228090422d091c2340978226098827f0a202c20ac02bd0a3427609c42600a2426d0928241087c20606501aa07601cc07301fa079420707c4215084821d08cc2a2091c23c09ac2bd0c602e80ce43ae0e0438f0eb0424107440a112c46a10b840d111843b10d4407110447a10d045011a04220fd43f0112441310143ee10403f10f983ce0f7c3dd0fec3ab0f4c3dc0f703b70ed83c80fa4403101841a103c44c11d84a913284ca13b051514e8554158858315e0592165c5bc16f45a716f45cb17945e6176c60a17c861318d4654, 48730),
    (281791, 0x14012407102940ca03bc10d04b015e06001b807401fb07e0202082c2180878219089c230092425b09b027e0a4429e0a902b00ad02a30a4c27e099c248086420207b01d3070c1d107481d007741eb081821908b823e093026309dc2830a282880a842b30b282e30c0432e0d303790e703bf0f803f5105842b1114456117c46611a447711bc464116844f113444d111042a107c41810084000fc03f80fb03e60f903ee0fbc3e20f883e90fac3e10f683d10f603dc0fc83f81048424111847a12a84df13e051c14bc55715d459716d05ba17245c517345c817445da17a85f417c85fa17f4610188863d, 48867),
    (288419, 0x70024011004801d00b8048016406201e009d03240f50448126050c15e05d419e06c81c8075c1ee084c22f08f4249097426909d427e0a1427d09e427409c427909dc272099c264096025c097c25f0970249090823408c423108ec23508b823108e8251099027d0a3429f0aa02b80b5c2fa0c503200cb433c0d683730e843c60f683ef104c438114046811c047c11f8483120047811b845c114844210e842a109c422106840a0ffc3ff0fc43ef0f843d10ef43c00f143d20f783d90f903f6108844911bc48b12884c3137c509147c53214f456015c858816705b317185ce17505cc17745e317e0608186062018ac6371914654194c659, 48528),
    (295274, 0x8802c00c403f00e004d0118039015c06701b009f02d80c003700f7042412b051015805fc19106801ac06e01d807c41fd08742380904251095025a09b025b096c26a097825609a0267097426809d427c0a1428f0a482920a482930a4828109e42860a0027b0a182910a742a40ad02cf0b942e90be43150c4031f0cd83360d5c36e0e003a00ef03de0ffc41b10f045d118446e120047211cc469114c455113443410d0430108042d1098412107c41c10043ff10083fc0fb03e50fd03f9100841c110045b11d049e13244e8140c51e14e8549152c55b15b056e160c58b162058f16945a816985bd171c5dd17cc5f7183c62518d866219b06881ad86b7, 48178),
    (0, 0, 0),
    (292202, 0x3000002c012c05301d009b02b40a903200ec03ac109048811d041c0e604340fb040412c04b81480500132053417f063019806a81a806b01b107701f407e021b08d424608dc26509fc2720a9c29009e027809ac27809a426d098c24f09582740a1427509e427e0a342920a582af0afc2cd0b6c2f70c103150ce43470d5836a0df03940e383be0ed83b40e8c39e0ed03aa0f083cf0f103d00f5c3d00f643e7101c417102c432118c43310ec44a113043b10b8459113444e116844a112044811c4487121847f118047011e448d129c4b6130c4cd13784f71478534153c56915ac58b15f8575160858115e856f164859616985b616ec5ce175c5f0180460718a8632, 47456),
    (295699, 0x1000b803a01c409c030c104041c11c047c11b047411504600f9044810b040811904bc14f053c151056c15f05dc175061418806441a90780208081823209942840a382950aa82b00a542860a542a00a1c27c09f82980a7828f0a1c2910a5027709ac27909e027a0a202990af42d60bbc30f0d1c3520d5c36c0dd437f0e1c3860e303900eb43b90f0c3df0fa03e70f903f00ff43f70f503cd0fac3fa0fac403105042f10c8436116046c112c433110844110dc42710a443a114045a1184484125c49212784b913204be13544de13dc512148854e159858316305a1169c594164858b15d456b15405561564575163c5bd179860418b0657195c66819a0659, 47246),
    (298294, 0x400001400c303a40ab01f00ed06581a6051c124057c19105fc15804c810604601790658159041c13306841da077c1cf06801a407e025109201f107702670c0c3090aa02700ad43140c9c2dd0a0025209802940ad0272087020409502ab0b2c298091c26a0ba035a0d082d60aec33e0fc440d0eec3280c643a1102c40a0e4c3300db0400118c4040d3c30e0dc841c11303e70dbc39711244f313444330fe042c12684e812d041c0e483bf12344f311b83a80e7c45a14204eb112c3bc0fc44d215c4542125844413b05cf181c59d14644fe15d862a198c5ba12d8497161864017504da11bc50617d0664183458016286771da87881bd864f, 46986),
    (288165, 0x3401f00f406d02900da0414131052c15805d418f069c1c007581e207b01e607b41eb07601d707601c006b01a1063017a060018b06a81c207601f107941d707441d2077c20108b824c09a427509c027309dc2940a9c2b90b442e30c083190cd834e0d843760dfc37a0dac3720d8c3510d7c35c0d943590ce03320c502ef0bb42f80be03070c6c32f0d6436d0e383b40f403fd105842910f046311ec48712c04cc13684ce12ec4a611f4465119c47111e4480124c48e11e0466117845b117c472120849612904a612cc4ba12f04cd13604e813cc4f613dc512148453c159859616dc5c717605f118006061888645192c64c195c669, 46916),
    (290780, 0x240000000001000400a0000011007803401bc0af03d014306241ba07b4207081c20a07f020c087c22508ec23908bc22f08b021907ec1dc06e81ac0634177057414d054c15d05ec19b06c41d3080c229090c253096c25e09b82880ac42c60be43280d583860e903b90f143cd0f4c3c40e8c3890dd035a0d2c33c0c8c3190c1830a0c182f70ba02df0b542ce0b2c2d00bc43130d1c39b0f24406110847812844c013284cb13244cd13684d213344d213244cf13584c512f84ab129449011e044c10a840c100840c104842c10fc457120c49e12d84b612f44cd13584f9148054915c85b017585f21854620192466219bc66d194c64018b061a182860a, 46692),
    (294757, 0x6403a01c80cf03740cc027c06e0114000000001401cc0d103c812a04d412b04d414004b014405a419d078020a093826f09dc25f091c23a08181d406dc19505c018005b017e06601d2083023308cc22608f8230088c217090c2740a2827f0af02e20b902df0c0c3340be02e50be43280d383440d683950e883db0f503c00e9c3820de43500be02d10b142db0bcc2f50c6c33c0d843920ef43df0f443c8101842c111842411a84b612fc4b712d04d712d848b118c466112c456111c46011b049c13304cd13e44ef13744c8128447e11c045310dc441117c4a7138851014ac540153c547153055d15e85a2178860418b064e195464318c46311844600170859e16d85ae, 46283),
    (296814, 0x5c02500b0044016c08002580a403100d003380ce03580db032c0cd035c0de03a40f90470133055418406a41cc079821808a022808e424208b020f082c1f507181a206a41b906b81be07bc1fd07e821d093026409902810a982af0aa42bf0b5c2b80a782b80b0c2a40a9c2d40c2830a0c743540dc836c0dcc3b50ed438e0e103910e143540d343570cec30d0c403380cac3230d683910ec43c10fe843010f845211cc48e11a045511ac467116c450116445310ec441116c46b11b447b12a84b813004d713ac4e613404ce12f04a1121448d126c491127c4ba131c4e01430539155856d16445ab16fc5d417c85f317785e317ac5ea179c5f718245fe17f861d189c62a, 46030),
    (297971, 0x14010407f02e40ef03b40d903480b903640f0046813604f0127042810d040014305a01850698186069c19e07881ef08a420b08001ec07701f507ec1fb07c020f07e41fa07cc22708c824709582860a842a40b202a50ab82920adc2cb0b702da0b102c40a482bf0b7031d0cfc3360cb83360d883600df03820e2c37f0dd43810dbc3570d583660d843800e743c10ef03b30ef03e9105442611704441128422105841f10e845810f044e107443510cc46811fc475125c4b313504bb13604c113104b013284e213ec4d613084a612584c01388521149854d14b0544152c563162c59a16b05b716fc5cb17405e3174c5fd17a45fc17e461518cc6651a2869d, 45726),
    (291788, 0x27013807102240a702f80c803940f7041011e04b0146054413c04b812704c412304f014704f8143051416b065c1ab06f81cc07501be070c1e007801ed07f41fd07cc1ee07c020f08e825009c828d0a3028c0a5c2b10ae42c90b382be0ab02970a0028d0a842a90af82cb0b3c2d00b943080cac34f0d8836d0dcc3610d4436d0df43750e2838c0e0837d0e0c39c0ef43d80fbc40010143ed0fbc409102440c10604080fcc3e40f703eb102841d10e4453117846111d449b12d44d313984e013584cb12c84c113304cd134c4d8134c4ba13184e6142452e14e854314e052a144c52514f054915bc584163c58f162458b16b05c717bc61118b062318d8642, 45466) ]
  | 149, 147 => [ (286687, 0x2002400e005001b809c03480e603500f0045812a04a410d043c15706b01c206d819a0640178057017406c81cf078c1e906b4184060c1b807801c505fc14604d815e06641d908e027709fc24509302910b482df0b842fb0c302fc0be43160c683180b902a80a282950ad02e80c843400cec3210c803290c803000b902e20bf83110c703350dc83a70e1435d0da83970f183dc0fbc410104441510a0440119c47211b047211d847711c0496133c4d211fc434102c403107844a1138430105c3e40f5c3fb113849912fc4ca13744d913004f515605ad17105ae163458015e859317345f51858606171c58515e0584163c59e17145c81644555, 48779),
    (287573, 0x6402f00fc06502280b803bc11004fc16805e01a106fc1c507ac1e507601cc06e019a064416a057014e04c414004e412c04c414f0524154058419106a41b707341f9086022008ec241094c26d09ac28c0af42d10be831a0c5c33f0d543560dec38e0e0836a0d4c34d0d343490ce43370c782ef0b642b80ac028509f82920aa82af0b3430b0cb83550dcc3880ed83e6102440b104c435112043911444601168466117c44a10f044411244481104459116445a112445a1178450112c44c10e84381100449115045111b048212784b6138850914b055816145a816fc5e117d8608181061a189060217a45d516a4587159853914c4507140050f, 48646),
    (277835, 0xf007402f011005301a006e02140b0036410d04c41390534155058c19606d81e207e81fb08101fd089825e09cc29009ec263099c23f091426c097427b09b4243099824508c825e091c259092c20307d01bf06bc1b506b01fa089421c08f41fb080c25409f02c30bbc2e60c003230cf83700dd43740e243b7103c41110244040f8040510c0430114445110543fc0f9c3e70ff0400106040110003e30f283ef105c42a113044a10b442710103ca0f443be0f483f80fcc3fe10244031064431113c47411d447a122849112f44dc140c53114dc543154855d160459b16c85d1170c5c9174c5cf17ac5eb17d860717d45f1, 48451),
    (280756, 0xb006402800a802e010c05d01c009f02dc0df03f4119053417105cc19406b81d5082c209085020a084823108e824109d026f096c26f09fc29509ec2710a0c26e096024f093424108641fd08101fc07a81e906e81e007dc217086820908f824d08ac25c09d426d0a5829d0b5c2f70b9c2fd0cc034f0d5836e0eac3c40f884121018422111c43110c843f11804771108440115c451111443710d043610043ff10844060ffc401100440d0fdc3f20f603de0fb03e20f883ea0fc83fa0fd83f1104842310dc46311e849912a84c513dc51614a8553158856d15fc582167c5af16ec5c617245d617a85ed17cc60017f8611185c620, 48534),
    (288032, 0x10000000000002200a0022009c055021c0a7030c0e20430120051c15f05e418d06a41bc07441ea080822308cc25e09ac27609e42840a4c2950a0c26d099026e09fc2690950248090423a091424f098425a090c23e08ec22e0884218088022b091c25e09ac25f09bc2960a842b50b6830e0c6c31b0c683290d383740e843ae0f2c3e9101c40d107044011c849c125c48d11d047811dc46a1148450110843510c442f10d04140ff43fb10083fe0fc83d90f203bd0efc3cf0f5c3dc0fbc4021068429113447a123c4ab13384e113d8503146453d150c55f15f859b16ec5d817685de179c5e61814609185c620189463118dc631191865a, 48288),
    (294391, 0x2000000f007403200e0050018806d01dc090028409f02a80a802a00ab02f00df03b810804c815605dc1af078c210087822308e022c08b4227089821a0814207083421708dc25b09d42890a4c2ac0a6c28e0a7c28909dc25e092c24d08fc240097426b0a082a20ae82cf0b1c2d60b882d50b842e10b202be0b282dd0bd43050cc835b0da038f0ec03ce0f843f61080432108442c10b0430114046111d0466118846d115844d112444410d041610504160fc43f1101c408104440f1080422106842310a042510d0452119447512504cc13b4510152857815f457d16545a2165c588163c57a158c55e15a857e16305b517385e017fc63e195c66f1a406ae1aa0690, 47967),
    (301005, 0x4000000000000fc045016c09a020408c02a008402fc0cf0384122040c10c04f0161061019f074821c081c21708dc23308e823708c8232085820c08501e50898232091427209242730a242690a242a00a882b60a6828a09f827d0a7c2bb0b642f70bac2f30bd02df0c183030c5432a0bd42d60bb82df0ba42f70c8c35e0d643830e4439b0f543ed0fe843610bc44f11b843a111c45d119447211e846a119c44b113c43d10b045410a842710743f110444081024438102840f10e8438110c46312884d412ec4d4141c50e157457115ec592162857d15e855d159c57115e059316045a716a45ac17a460318a866f19cc69a1aa869f1ab86b81af06b7, 47565),
    (0, 0, 0),
    (298571, 0x1200b4041013807102400af03580f604241160464112044010d043810703fc0f9040c115048012b04c81420518154057c16b05d817e062c1a607401f208a025109e02910ac02cb0b702df0b3c2c10ac82a70a7c29b0a602980a542990a6c2980a4c28609cc268098825f098026809f429c0b102ee0c6833d0d783700e283a00eb03af0eb43b60ee83cd0f543eb0fd03fe100c40c105c41310384031010402102c4111050417108442910c843f10f043d10c842e10cc43c1108447112c455117446811e0489123849612904b913504ec141c52a156857716485a316c45b816f05ba16b45a0164458115c857015cc58416785af17205eb184062318fc6511970666, 46941),
    (286193, 0xa009c02b00e805c01c806601b804901ac09702fc0ec039c0d9041814e063c1f4082422607c41cf07701e107c41fa07801ce07a41c106c81a307cc1f807201aa068c19306c019f05f01b1072c1e607cc1f107c422b08fc27c0ae42ec0b082e30c5831a0be42fb0d2c3570ddc3330b142c00da03960e3037b0c743500dac3640bb42e50c8c33b0c742f10ad02f60cec3880ea83ba10184140fcc4001038412116846410e442a108c43f12144db13404c113284bc12f04ab117845011a046c114c44d110c458122849f128c49913404931248471114845c12104c313a44fe13c8510144057316cc5e4182c600184860517f860f188860218105d816a059c, 46693),
    (289100, 0x6802100d4051015807702680ba037c0ee045413a0520169063019b06fc1cd07941ee07b820007fc20207ec1f007b81cc072c1bf06a81af06ac1a506d019e06ac1bf06a41dc07881e408101f4085023d09442830a6c2940b4c2d90be43330c8c33f0d043310d9837d0da437c0d743500d8034b0da035f0cd03390c8c31f0cac30a0c243070be83250cb83550dd035f0e3c39e0ea43f20ff041610e444311d448d123c4be12904ac13204b013384b612844ab1234490126447a11fc4821184471117c46611b845d11c047911d8481125c4a913144da13cc51214a05441568575162c5a316d05c9175c5e517dc605185862118b863b18bc63a, 46656),
    (293390, 0x1802a012006001cc08402980c303580f0042c10e046411c04e014c057417d062c19506f01d607541f307d01ed07ec1f607a81fb080420207b01ea07a41e007801dd07681c807941f0077c1f4087822408ac24d09a828b0ad42e40bd42fe0c9c33a0cdc3400d5434d0d203410d203530d743610d3833f0d043460cc43320cbc3330ce83460d083600df437e0de83890e943b00f203d30f803df102441c1078438117046a11cc48a12804b812e44cb131c4a612e44b3124449112704921208480120047f11f447911b046b11e049312784b913804f31438538150455a162c594162c59a16d05b3172c5d7175c5d017e4617187864019506591938653, 46381),
    (296671, 0x900a805e02640b103500f5046011d049812f04c413f04d413e055016d05bc17f05dc17705f416a05d0182068c1ad074c20208a022d08bc23a0900248089c22d08c821807bc1f1082021e08c024e09b827e0a4c2980a982c20b2c2dd0bb42f80c583390d1c3420d0c3440c9431a0c6831b0c3c3040bf43210d0c3460dcc3950ecc3b00f003c90f603c90ed83b60f083d00f283e70fb83ec10083fa0fcc406106c414109c43b118047e12584a112f44d413184c413504cb1284480118c46711a047012344c013404cd13644f8141450a149052814f454c157056815bc57a163458f160058c16645ab16a85cb17a860018a865119a466c1a306b2, 46023),
    (297013, 0x1600ec05501c0089028c097025c0b6030c0cf036c0da03700c602d80b702e40cd03a80fc0488148058819606e81ea08502350940255090022108081e907641d4074c1db074c1bb06f41b707581fd0884249096426a09e427c0a742c00b242d90b2c2b90a9428a0a582ae0af42f70c2832c0d6034a0d943780e303b40ecc3a90e9c3720d8c3480ccc34f0d103370cc030f0c683260d1039f0f343fd10b44351140465119848512104861210458113c44410dc444112045d11cc47111cc46f11f849412c44d513c44f913a84d212d44a8128c4a3129c4ae12c04b112ec4e9147054c15d459c16cc5c917405c8176c5e217c45ef17b45ff17fc5f217985db17a46031824602, 45757),
    (299146, 0xe00dc06a02640c803740e903900dd039c0f00400111047012604dc13404d013104d415105ac19b06fc1c607481e1078c1ee0808219085420107e01ec077c1ee0830216084c21408c423e09482750a342990aa02b50b102c20af82be0af02b40b102ce0b6c2e40b802e00bf03230cf03540dbc3700d9c36a0dec3900e2437f0df436a0d503660dd83830e4039d0ec43c30f583f3102441c10a843a10fc447111843810b043310e4437112c44f1124450119047f123c4a713204c912f44c213504d513684d913704c412fc4c9133c4d613904fb147052f150c554156056515c8586168c5c017405d417445d117405d517c8602184062418fc65d19ec690, 45468),
    (289222, 0x500320158078024c0ae03080d503a40fd046c13e0558158052013c05001470518134049812c050815c058c15f05a818306601a706b81ba07201cd075c1dd077c1e607cc20b0894236091825909bc28b0a642a50ad42c00b0c2b80aac2a50a6c2900a482930a5c2960a5c2aa0aec2d20bb83090c9c33c0d1034e0d643670dd83790e1838d0e2c38a0e3039e0ec83bf0f483e30f9c3e80f8c3e80fcc3f20fcc3ed0f8c3dd0f403ce0f7c3f5104042310d044e1178474124c4b2133c4d813684de13544ca13184c7135c4db13484ca13084cc136c4ea140050f14505181454517144c50f149053c153455a15a057f164859b16c85c9177c5ff186462e18d462c, 45206),
    (288207, 0x13009802700cc05301d808602600bc038c0f9043812d050015b05b416b059816905ac16405701540538145051c151054415d05a016705f818e06781a906d41c107541f10800201085823c095c25e09dc28e0a7c2ae0aec2c40b002c10ad42b00ab829e0a3c2840a0c2870a242970a642a90b202e70bd43050c943410d643620dbc3840e4839e0e783ad0f043bf0f083d20f7c3d80f603df0f7c3dc0f483ce0ef43b90f1c3c10ef03c20f383ed100441510a845111c0488127c4ba132c4cd136c4e713944e413604d413584db134c4c413384d013584da13684d513644e913c04e913cc505143451814d454f158c57a16345a016d85d2178c5eb17fc61b1878611, 45027) ]
  | 149, 148 => [ (285424, 0x800000180000000032021c0c3037010304440fb039c0ed04d8186062c17f069c1c0064418106b81a6060014b056019e06ec1a206cc1f007a81b206b41b2065015504c815706dc215091426509cc25c096c27f0ac02e10be42f20ba030a0c8430a0bb02d70af82aa0a4c2b80bd03150c303220d883660c982f20b5c2c40aa42c50c443540d8434a0d6c36a0d583680eb03de0f703e4104843010c84281104465113041b10a445111a848613644f41314482112043910983ef0fa441610c841c108c44410f843810ec45212404d313984e613cc50614b056215ec59f17105a515a858e178860c17f05f917fc5db15c853f16285b515e855116085b3, 48545),
    (290213, 0x3c03501e00b203380f204a415405a018406b01d407a41db07901f707201ac065c18c05d015c04f413f04b811804bc140053c153053016906481b107c421408ac23b092c247094826a09c428b0a382a10b3c2fb0be032b0d603800e4036b0e7439e0e083880dcc3670d5c3280c943100bd42c70acc29d0a142a80a882b50b902ea0c903580d943a50f143ab0fb8409106842e1074448116044c1128457117044e10b043110f445010e445411a04821234482121447d11bc46511c445b1140450113444c116046d126c4c0136c50d14c855416145bb17905f517f46081884617189063618c860d175c59d1604571154453c14a451c, 48409),
    (279728, 0x1f0110054013c04701a009402e00b603700e0049413a0490125055c1bb065414f059c1ed08681cc06cc22c0a0422507e422b098c23e0960266090c24a095428208a02250a402cf096420809242d0096c1d7078025e09581c806d0263098420b099426909782920ba82b20a5033e0d902de0bb83b60ffc3300cd83d40fe439c0e344190ff84080fe040c101c41e111842d0f2c3c5112c45d0f4c39310884780ff43b9110c47a103c3df10ac461107c3f00ff83c50f7841310783f0100843811b844410bc470126849412044c2144c51413d850d157c57615ac57d16c05c616c459c17445f017f85da16d45c017505f3176c5d4, 48152),
    (279871, 0x2001000d003a0124067021809a02c80cf03a011004d814b05e819e06801b406f41e2079c20a0848232092c25c09942700a0827c09c827709742650980250091424508d8220086820d083c215081420408281fe07a81e507d41ec081021908dc24d09a42730a3c2b40b1c2d50c1431e0cb43480d6c3770e443a90ec03d10fe040b10884391120450113843e10c4449112043310d443210c44251048414109c433105041310684120ff03e90f903e40fa03dc0f5c3f30ff43fd100041310984381110443118c48412404af13404f2140451d14cc54f15d857c163c59916e05b0170c5d417745ed17e05f818005fd17ec600, 48269),
    (286748, 0xa0014005403400e005101c806001fc0ac031c0ec0454124050016c06241af07401d607cc221087c23708e823a095825c095c274098c25809d827209a427d09a42710a20263093825108d822c08e021f08a022c0854230091422708d8240093027409e42760a7c2a90a702bd0b082cc0c243190cc83610d9837b0ec43bc0f504001010420114044f116445f1134474121c4661198468115845d113842f10d8427101441e10503f60fbc3e50f903f90f603cf0fa43e40f9c3ec0f903f6103c4231158475121049e13244e2140851814b054915c057c166059616505ac16e45c2174c5d517b4604180460a186463718f063f18f8644, 48056),
    (294776, 0x4402400c80480158059018c066018806c01dc082022c09202840ba032c0df03e411804d815c06101ab07341e607f020c0850219089022f08c823108bc23208c82370914250096c26409cc2800a082870a3028209cc2650994262097c26509c027c09e42830a4429b0aac2bc0b402dd0b6c2dd0b942ea0bb02ec0bfc30e0c9833d0d703760e483aa0f203dd0fd841410c4446114c458117c45f115845b1174459113444b111c44210d843810c0425105c416106c4191058412105440e100c407103041c10cc44e11b448712884c0139c506148453e156c56a15e0581160858315fc5811608584163c59d16cc5bc17245e217d060c18b464c19a86891a4c698, 47702),
    (300136, 0x4801300a4044014003d00a006c02740ba02ac09a02dc0ac035011005a8148052415006101c607d422f08f422d085c2190900246097023b084c218088425408dc25d08cc2580920263097829b0a2828409b02910a0c28e09b829b0b0c2c50ad82c10b742b30b882c80c5c3070be82bf0bcc2e20be42f60d042f80cac34a0e3c3bb0f743d10ebc3ca0f8c43e113c492111446f10e845611704ab120c48110f4470117c46a114445b1114407102041210ec429100c3e70fe0411105842211a8473126048b13304c813d0500150056615c457c15c8564158057f167858b163c580160459516dc60718886221840637199067d1a746af1abc6a81ab069d, 47307),
    (293385, 0x22011805c02500af02d80c802f00bb03740e103a8104042010d044c108045011c048013004f4140050414604f01490534168062019b06741c307781e6083421e090427309e82830a5c2960a282850a202910a6828d0a3828309dc26909d426709d028f09c027d0a2426b09ec28b0a282c10bac2e20c583230cc03550d603750ee43bf0ea43c30ee03b50ef43ab0f2c3d60f043d20f5c3ca0f603da0f403fe0ff03fa10444221074411106842210e844b114445e1190460118c46511ac486122447d123847c11fc47f11d047a12784ae13184df13b05011444524151856d15fc58b166058f162859216405a816bc5b316b859d165059916705c017785ef182c60a, 46985),
    (0, 0, 0),
    (285748, 0x18000009c046008803c01f409f03200e6040411a04a4183067c1b2071c1c807501f8083023308bc1d0088c21208481db07241d7062c186066c19e062c14a06301af06801b206b41d906fc1d507e0231087824f09a02a30b8c2c60c383340cdc3270c443a80ce830a0e943260cc83630c343840d943110d5c3270d983100c043590a602e80db02e70c343210da83900dbc3d60f543e21034419120c49110dc47812a449b12b049e12f44ac12004e113344a4123046b127c46d1184480113443c1114472121046111a846711c048111f04851274491129c4d913f4526150455d15c85a2172c5da181060b17dc5fa1808610186862318505eb, 46462),
    (289997, 0x11008802e010c05801a809602880d503ec111047014d05b415d06781bb07041d707801e407d01ed08081fe08381d4074c1bd073c1c506c01c006bc1a806881c4070c1c307481da07a81f807f022b08cc24e09902960a702bf0b442fa0c043110cf03350d7434f0d703690dc43690da03630d5c35d0d8033b0d1c3340d3031b0c1c3170c3832c0c6c3340cd434d0da43990e503ae0f4c3e90ff041d10f447611d848c12784ab12c44bb13304c5130049712e04a3127448e124847e11c447f11d446a11a445811d446e11ec48712384a5126c4bf135c50f13dc53014e4551158c58216605b517045cd17b05f317ec61218a062e18d464418cc649, 46432),
    (293733, 0x4c02500a003b0168074023c0a402ec0d003880ef03ec10a045812004a4135050414f058c17806341a606f81cf07581da07a01fb082020507f81fb07f81fe07e01f207d01f607c81ea07a81f307fc206083021d08c824509782800a9c2ca0b8c2fa0c483270cc03320ccc33d0d0c3400ce03360cf03460d203430cf433b0cec3370ce033d0d3035d0d9c36d0dec38d0e883b00ef03c30f343d20f643e60fe0409104c41d10b8447117446d11e849312984ac12944a612b84b312a84a012704a01278495123848d123c48d1224482121848e12804ba13604f61444529150c56015e858c165859d16885a916b05ae16cc5c517645f018286171898645193c650, 46109),
    (298091, 0x10000000000000f00e806a02680d4043413504f413304b4129047011504b414d057416905ec18e067c198061817e05e817f06681c90810231092823d091424d092c22f08a8229089420107c0202086c225088023a09a02940a442b30b302e50b882dc0b9c3060c7833a0d4c3650de43690d1c3100c103030c082f30c283300d7036a0dfc3af0f303bf0e943ad0efc3d00f2c3da0f7c3e00f2c3d70f98402102c4151074416109842710dc4431194478129c4be13804f713f84e413084a3120845c1134467121049812984c213544d613244dd1424521147452c153857015ec58316505a8166858316105a116b05af16ec5d817cc60a188c6551a186ab1b086d0, 45809),
    (297022, 0x9c068026009b026009d026c0a203180dc03a00eb03400a602880c803680de039410103e8109050419007181ec080c20f089823c08f4234089c206075c1b607141d1076c1d207841d407581e1080c229095026609a42840a642a40b082e50b4c2b80ab02ae0a442a60b642f10b6c2f90c943490dd438f0e7c39e0e243870e443990e2c36f0d9c3440c943170cf033b0ca032d0d8836c0dd43d710bc43a10f845911a047111f048911ec46a1114438110846811b84691188454110c45b120c4a412dc4d013344c8135c4e513ac4d913384ab126c491129c4b9136c4ff145851b152057b16805bb17485d617205c317045e217dc61118045f317a05e2170c5d117e061c, 45426),
    (297488, 0x1400c805301d408602780b203200e603e4107042810c0428111045c114047811c049413d053416205ec18806741bb075c1f5082c212082820b07e01f207d01e707b01f307d020a087022708fc24709602700a0829c0ab42b60af42be0afc2c20b1c2bc0ae82ba0adc2ce0ba42fe0c943370d0035a0d7836b0ddc3740dd83790dd437a0ddc3710da83620d8c36e0e1c3980ee03cc0f7c403106042d111043d10e443810a443210e443510f443b10f44451138459119847712144a212e44cd13744da134c4d3130c4c513244bb13144c513244e313e450e14a4534150c553158c5761624590164859b166c5ae16ec5c117385cc17685f11850638195465d194c654, 45202),
    (288588, 0x22010005c020409002bc0c3034c0f5046013604f41500598164058015905401510538142053815a055c15b056816805dc180060418d06a81bd070c1cb07341e007d42070870239091425409e02940aa42aa0a982b40b102c00acc2ac0ac42a10a5c28d0a1828b0a242910aac2c60b542e40c0831a0cac3350d183690e0c3840e083900e743b00ec03af0ed83cb0f403db0f943e00f6c3dc0f683dd0f643c20ee43ca0f603de0f803e40ff441310a043f119c48a126c4b213284d1136c4d513684e713884d613584dd134c4c712f44c5135c4e013704dd13ac4f513e850d1418509145851714b855615c8582163c59616945b7176c5f9185462a1878627, 45006),
    (291325, 0x180160094031012c06001cc08d02a80c803900f904701330528151059016b05f818e064418205dc17605c417405b416e05ac16e059c17305e418106281a506f41d407801f10814221090425b09c827f0a502a20adc2ba0af82bf0b182c00b0c2be0ac829f0a682990a802a30a702a70ad02c60b402e30bdc3150cb034b0d943790e043920ea43c00f403d80f783e00f7c3df0f8c3d80f603d10f643ce0f083b50ee43ba0f043d50f983ea0fc440a109c446115846f12304ac12d84cb13544df13784ed13d44f613b04e213784d813544ce13304c513144c913604d1133c4d413d0501146052c1500554159457e16545b516f45cc17945f5181c60f185862f18b062b, 44806),
    (295038, 0x1c02300dc023008403a010803f017807802200af03400e903d010b04ac164057415905a4192066c19406541a2065c191062818b066c18c061817a05f818d06941a306d41b707741f007e821a092025a09a42640a302b60ad02bb0af82cc0b482c20af42d90b142c50aac2a60ae02bd0adc2c10ac82cf0b7c2e10bfc3170cdc3470d083660e703a40ef03b60f403e50f743db0fe03ed0fcc3d40f243da0f583d40f383b90f203d50f2c3e20fa440c1068411109c45e11c448d120c4a513204ca13344e713cc4fe13944da13c44ea13a84d913304ca13244bf13444c713684df138c4e714145271524542153c576164c5a2168c5c217805fd183462c1878621187463618a8611, 44474) ]
  | _, _ => []
private def packingTable (b c x : ℕ) : ℕ × ℕ × ℕ :=
  (packingRow b c)[x-fourthFloor b c]?.getD (0,0,0)

private def remainingSquares (b c x : ℕ) : ℕ := (packingTable b c x).2.2

private def packingCase (b c x : ℕ) : Bool :=
  let cert := packingTable b c x
  (cert.2.2 == 0) || packingCheck [159,b,c,x] 5 300 cert.1 cert.2.1 cert.2.2

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_135 (x : ℕ) (hx : 135 ≤ x) (hX : x < 135) :
    packingCase 148 135 x = true := by omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_136 (x : ℕ) (hx : 136 ≤ x) (hX : x < 136) :
    packingCase 148 136 x = true := by omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_137 (x : ℕ) (hx : 137 ≤ x) (hX : x < 137) :
    packingCase 148 137 x = true := by omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_138 (x : ℕ) (hx : 136 ≤ x) (hX : x < 138) :
    packingCase 148 138 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_139 (x : ℕ) (hx : 135 ≤ x) (hX : x < 139) :
    packingCase 148 139 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_140 (x : ℕ) (hx : 135 ≤ x) (hX : x < 140) :
    packingCase 148 140 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_141 (x : ℕ) (hx : 135 ≤ x) (hX : x < 141) :
    packingCase 148 141 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_142 (x : ℕ) (hx : 135 ≤ x) (hX : x < 142) :
    packingCase 148 142 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_143 (x : ℕ) (hx : 134 ≤ x) (hX : x < 143) :
    packingCase 148 143 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_144 (x : ℕ) (hx : 134 ≤ x) (hX : x < 144) :
    packingCase 148 144 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_145 (x : ℕ) (hx : 134 ≤ x) (hX : x < 145) :
    packingCase 148 145 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_146 (x : ℕ) (hx : 131 ≤ x) (hX : x < 146) :
    packingCase 148 146 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_148_147 (x : ℕ) (hx : 131 ≤ x) (hX : x < 147) :
    packingCase 148 147 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_133 (x : ℕ) (hx : 133 ≤ x) (hX : x < 133) :
    packingCase 149 133 x = true := by omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_134 (x : ℕ) (hx : 134 ≤ x) (hX : x < 134) :
    packingCase 149 134 x = true := by omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_135 (x : ℕ) (hx : 135 ≤ x) (hX : x < 135) :
    packingCase 149 135 x = true := by omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_136 (x : ℕ) (hx : 134 ≤ x) (hX : x < 136) :
    packingCase 149 136 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_137 (x : ℕ) (hx : 134 ≤ x) (hX : x < 137) :
    packingCase 149 137 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_138 (x : ℕ) (hx : 134 ≤ x) (hX : x < 138) :
    packingCase 149 138 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_139 (x : ℕ) (hx : 133 ≤ x) (hX : x < 139) :
    packingCase 149 139 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_140 (x : ℕ) (hx : 134 ≤ x) (hX : x < 140) :
    packingCase 149 140 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_141 (x : ℕ) (hx : 134 ≤ x) (hX : x < 141) :
    packingCase 149 141 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_142 (x : ℕ) (hx : 134 ≤ x) (hX : x < 142) :
    packingCase 149 142 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_143 (x : ℕ) (hx : 134 ≤ x) (hX : x < 143) :
    packingCase 149 143 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_144 (x : ℕ) (hx : 134 ≤ x) (hX : x < 144) :
    packingCase 149 144 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_145 (x : ℕ) (hx : 134 ≤ x) (hX : x < 145) :
    packingCase 149 145 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_146 (x : ℕ) (hx : 129 ≤ x) (hX : x < 146) :
    packingCase 149 146 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_147 (x : ℕ) (hx : 130 ≤ x) (hX : x < 147) :
    packingCase 149 147 x = true := by interval_cases x <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem packingCert_149_148 (x : ℕ) (hx : 130 ≤ x) (hX : x < 148) :
    packingCase 149 148 x = true := by interval_cases x <;> decide +kernel

private theorem packingChecked (b c x : ℕ) (hb : 148 ≤ b) (hB : b ≤ 149)
    (hc : thirdFloor b ≤ c) (hC : c < b) (hx : fourthFloor b c ≤ x) (hX : x < c) :
    packingCase b c x = true := by
  interval_cases b <;> norm_num [thirdFloor] at hc <;> interval_cases c
  · exact packingCert_148_135 x ((by decide +kernel : fourthFloor 148 135 = 135) ▸ hx) hX
  · exact packingCert_148_136 x ((by decide +kernel : fourthFloor 148 136 = 136) ▸ hx) hX
  · exact packingCert_148_137 x ((by decide +kernel : fourthFloor 148 137 = 137) ▸ hx) hX
  · exact packingCert_148_138 x ((by decide +kernel : fourthFloor 148 138 = 136) ▸ hx) hX
  · exact packingCert_148_139 x ((by decide +kernel : fourthFloor 148 139 = 135) ▸ hx) hX
  · exact packingCert_148_140 x ((by decide +kernel : fourthFloor 148 140 = 135) ▸ hx) hX
  · exact packingCert_148_141 x ((by decide +kernel : fourthFloor 148 141 = 135) ▸ hx) hX
  · exact packingCert_148_142 x ((by decide +kernel : fourthFloor 148 142 = 135) ▸ hx) hX
  · exact packingCert_148_143 x ((by decide +kernel : fourthFloor 148 143 = 134) ▸ hx) hX
  · exact packingCert_148_144 x ((by decide +kernel : fourthFloor 148 144 = 134) ▸ hx) hX
  · exact packingCert_148_145 x ((by decide +kernel : fourthFloor 148 145 = 134) ▸ hx) hX
  · exact packingCert_148_146 x ((by decide +kernel : fourthFloor 148 146 = 131) ▸ hx) hX
  · exact packingCert_148_147 x ((by decide +kernel : fourthFloor 148 147 = 131) ▸ hx) hX
  · exact packingCert_149_133 x ((by decide +kernel : fourthFloor 149 133 = 133) ▸ hx) hX
  · exact packingCert_149_134 x ((by decide +kernel : fourthFloor 149 134 = 134) ▸ hx) hX
  · exact packingCert_149_135 x ((by decide +kernel : fourthFloor 149 135 = 135) ▸ hx) hX
  · exact packingCert_149_136 x ((by decide +kernel : fourthFloor 149 136 = 134) ▸ hx) hX
  · exact packingCert_149_137 x ((by decide +kernel : fourthFloor 149 137 = 134) ▸ hx) hX
  · exact packingCert_149_138 x ((by decide +kernel : fourthFloor 149 138 = 134) ▸ hx) hX
  · exact packingCert_149_139 x ((by decide +kernel : fourthFloor 149 139 = 133) ▸ hx) hX
  · exact packingCert_149_140 x ((by decide +kernel : fourthFloor 149 140 = 134) ▸ hx) hX
  · exact packingCert_149_141 x ((by decide +kernel : fourthFloor 149 141 = 134) ▸ hx) hX
  · exact packingCert_149_142 x ((by decide +kernel : fourthFloor 149 142 = 134) ▸ hx) hX
  · exact packingCert_149_143 x ((by decide +kernel : fourthFloor 149 143 = 134) ▸ hx) hX
  · exact packingCert_149_144 x ((by decide +kernel : fourthFloor 149 144 = 134) ▸ hx) hX
  · exact packingCert_149_145 x ((by decide +kernel : fourthFloor 149 145 = 134) ▸ hx) hX
  · exact packingCert_149_146 x ((by decide +kernel : fourthFloor 149 146 = 129) ▸ hx) hX
  · exact packingCert_149_147 x ((by decide +kernel : fourthFloor 149 147 = 130) ▸ hx) hX
  · exact packingCert_149_148 x ((by decide +kernel : fourthFloor 149 148 = 130) ▸ hx) hX

private theorem packingNeed_sound (b c x : ℕ) {R A : Finset ℕ} (hd : DistinctSums A)
    (hnd : [159,b,c,x].Nodup) (hdis : Disjoint [159,b,c,x].toFinset R)
    (hA : [159,b,c,x].toFinset ∪ R = A) (hR : R.card = 5)
    (hcert : packingCase b c x = true) : remainingSquares b c x ≤ sqSum R := by
  change ((remainingSquares b c x == 0) ||
    packingCheck [159,b,c,x] 5 300 (packingTable b c x).1
      (packingTable b c x).2.1 (remainingSquares b c x)) = true at hcert
  rcases Bool.or_eq_true_iff.mp hcert with hz | h
  · have hzero : remainingSquares b c x = 0 := by simpa using hz
    simpa only [hzero] using (Nat.zero_le (sqSum R))
  · exact packing_sound (xs := [159,b,c,x]) (A := A) (R := R) (k := 5) (L := 300)
      (level := (packingTable b c x).1) (table := (packingTable b c x).2.1)
      (need := remainingSquares b c x) hnd hdis hA hd hR h



/-- The bit at index `j` is clear only if the prefix realizes the signed
difference `j - c`. The invariant applies throughout the stored interval. -/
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


private theorem noTail_148_135 : tailRange 148 135 = true := by decide +kernel


private theorem noTail_148_136 : tailRange 148 136 = true := by decide +kernel


private theorem noTail_148_137 : tailRange 148 137 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_138_136 : tailOffset 148 138 0 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_138_137 : tailOffset 148 138 1 1 = true := by decide +kernel


private theorem noTail_148_138 : tailRange 148 138 = true := by
  have hn : 138-fourthFloor 148 138 = 2 := by decide +kernel
  exact ((tailRange_eq 148 138).trans (congrArg (tailOffset 148 138 0) hn)).trans (@tailOffset_join 148 138 0 1 1 tail_148_138_136 tail_148_138_137)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_139_135 : tailOffset 148 139 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_139_137 : tailOffset 148 139 2 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_139_138 : tailOffset 148 139 3 1 = true := by decide +kernel


private theorem noTail_148_139 : tailRange 148 139 = true := by
  have hn : 139-fourthFloor 148 139 = 4 := by decide +kernel
  exact ((tailRange_eq 148 139).trans (congrArg (tailOffset 148 139 0) hn)).trans (@tailOffset_join 148 139 0 3 1 (@tailOffset_join 148 139 0 2 1 tail_148_139_135 tail_148_139_137) tail_148_139_138)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_140_135 : tailOffset 148 140 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_140_137 : tailOffset 148 140 2 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_140_138 : tailOffset 148 140 3 2 = true := by decide +kernel


private theorem noTail_148_140 : tailRange 148 140 = true := by
  have hn : 140-fourthFloor 148 140 = 5 := by decide +kernel
  exact ((tailRange_eq 148 140).trans (congrArg (tailOffset 148 140 0) hn)).trans (@tailOffset_join 148 140 0 3 2 (@tailOffset_join 148 140 0 2 1 tail_148_140_135 tail_148_140_137) tail_148_140_138)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_141_135 : tailOffset 148 141 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_141_137 : tailOffset 148 141 2 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_141_138 : tailOffset 148 141 3 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_141_140 : tailOffset 148 141 5 1 = true := by decide +kernel


private theorem noTail_148_141 : tailRange 148 141 = true := by
  have hn : 141-fourthFloor 148 141 = 6 := by decide +kernel
  exact ((tailRange_eq 148 141).trans (congrArg (tailOffset 148 141 0) hn)).trans (@tailOffset_join 148 141 0 5 1 (@tailOffset_join 148 141 0 3 2 (@tailOffset_join 148 141 0 2 1 tail_148_141_135 tail_148_141_137) tail_148_141_138) tail_148_141_140)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_142_135 : tailOffset 148 142 0 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_142_136 : tailOffset 148 142 1 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_142_137 : tailOffset 148 142 2 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_142_138 : tailOffset 148 142 3 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_142_140 : tailOffset 148 142 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_142_141 : tailOffset 148 142 6 1 = true := by decide +kernel


private theorem noTail_148_142 : tailRange 148 142 = true := by
  have hn : 142-fourthFloor 148 142 = 7 := by decide +kernel
  exact ((tailRange_eq 148 142).trans (congrArg (tailOffset 148 142 0) hn)).trans (@tailOffset_join 148 142 0 6 1 (@tailOffset_join 148 142 0 5 1 (@tailOffset_join 148 142 0 3 2 (@tailOffset_join 148 142 0 2 1 (@tailOffset_join 148 142 0 1 1 tail_148_142_135 tail_148_142_136) tail_148_142_137) tail_148_142_138) tail_148_142_140) tail_148_142_141)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_143_134 : tailOffset 148 143 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_143_137 : tailOffset 148 143 3 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_143_138 : tailOffset 148 143 4 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_143_139 : tailOffset 148 143 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_143_140 : tailOffset 148 143 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_143_141 : tailOffset 148 143 7 2 = true := by decide +kernel


private theorem noTail_148_143 : tailRange 148 143 = true := by
  have hn : 143-fourthFloor 148 143 = 9 := by decide +kernel
  exact ((tailRange_eq 148 143).trans (congrArg (tailOffset 148 143 0) hn)).trans (@tailOffset_join 148 143 0 7 2 (@tailOffset_join 148 143 0 6 1 (@tailOffset_join 148 143 0 5 1 (@tailOffset_join 148 143 0 4 1 (@tailOffset_join 148 143 0 3 1 tail_148_143_134 tail_148_143_137) tail_148_143_138) tail_148_143_139) tail_148_143_140) tail_148_143_141)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_144_134 : tailOffset 148 144 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_144_137 : tailOffset 148 144 3 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_144_138 : tailOffset 148 144 4 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_144_140 : tailOffset 148 144 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_144_141 : tailOffset 148 144 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_144_142 : tailOffset 148 144 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_144_143 : tailOffset 148 144 9 1 = true := by decide +kernel


private theorem noTail_148_144 : tailRange 148 144 = true := by
  have hn : 144-fourthFloor 148 144 = 10 := by decide +kernel
  exact ((tailRange_eq 148 144).trans (congrArg (tailOffset 148 144 0) hn)).trans (@tailOffset_join 148 144 0 9 1 (@tailOffset_join 148 144 0 8 1 (@tailOffset_join 148 144 0 7 1 (@tailOffset_join 148 144 0 6 1 (@tailOffset_join 148 144 0 4 2 (@tailOffset_join 148 144 0 3 1 tail_148_144_134 tail_148_144_137) tail_148_144_138) tail_148_144_140) tail_148_144_141) tail_148_144_142) tail_148_144_143)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_145_134 : tailOffset 148 145 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_145_137 : tailOffset 148 145 3 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_145_138 : tailOffset 148 145 4 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_145_141 : tailOffset 148 145 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_145_142 : tailOffset 148 145 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_145_143 : tailOffset 148 145 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_145_144 : tailOffset 148 145 10 1 = true := by decide +kernel


private theorem noTail_148_145 : tailRange 148 145 = true := by
  have hn : 145-fourthFloor 148 145 = 11 := by decide +kernel
  exact ((tailRange_eq 148 145).trans (congrArg (tailOffset 148 145 0) hn)).trans (@tailOffset_join 148 145 0 10 1 (@tailOffset_join 148 145 0 9 1 (@tailOffset_join 148 145 0 8 1 (@tailOffset_join 148 145 0 7 1 (@tailOffset_join 148 145 0 4 3 (@tailOffset_join 148 145 0 3 1 tail_148_145_134 tail_148_145_137) tail_148_145_138) tail_148_145_141) tail_148_145_142) tail_148_145_143) tail_148_145_144)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_131 : tailOffset 148 146 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_133 : tailOffset 148 146 2 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_134 : tailOffset 148 146 3 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_137 : tailOffset 148 146 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_138 : tailOffset 148 146 7 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_140 : tailOffset 148 146 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_141 : tailOffset 148 146 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_142 : tailOffset 148 146 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_143 : tailOffset 148 146 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_144 : tailOffset 148 146 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_146_145 : tailOffset 148 146 14 1 = true := by decide +kernel


private theorem noTail_148_146 : tailRange 148 146 = true := by
  have hn : 146-fourthFloor 148 146 = 15 := by decide +kernel
  exact ((tailRange_eq 148 146).trans (congrArg (tailOffset 148 146 0) hn)).trans (@tailOffset_join 148 146 0 14 1 (@tailOffset_join 148 146 0 13 1 (@tailOffset_join 148 146 0 12 1 (@tailOffset_join 148 146 0 11 1 (@tailOffset_join 148 146 0 10 1 (@tailOffset_join 148 146 0 9 1 (@tailOffset_join 148 146 0 7 2 (@tailOffset_join 148 146 0 6 1 (@tailOffset_join 148 146 0 3 3 (@tailOffset_join 148 146 0 2 1 tail_148_146_131 tail_148_146_133) tail_148_146_134) tail_148_146_137) tail_148_146_138) tail_148_146_140) tail_148_146_141) tail_148_146_142) tail_148_146_143) tail_148_146_144) tail_148_146_145)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_131 : tailOffset 148 147 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_135 : tailOffset 148 147 4 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_137 : tailOffset 148 147 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_138 : tailOffset 148 147 7 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_140 : tailOffset 148 147 9 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_142 : tailOffset 148 147 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_143 : tailOffset 148 147 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_144 : tailOffset 148 147 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_145 : tailOffset 148 147 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_148_147_146 : tailOffset 148 147 15 1 = true := by decide +kernel


private theorem noTail_148_147 : tailRange 148 147 = true := by
  have hn : 147-fourthFloor 148 147 = 16 := by decide +kernel
  exact ((tailRange_eq 148 147).trans (congrArg (tailOffset 148 147 0) hn)).trans (@tailOffset_join 148 147 0 15 1 (@tailOffset_join 148 147 0 14 1 (@tailOffset_join 148 147 0 13 1 (@tailOffset_join 148 147 0 12 1 (@tailOffset_join 148 147 0 11 1 (@tailOffset_join 148 147 0 9 2 (@tailOffset_join 148 147 0 7 2 (@tailOffset_join 148 147 0 6 1 (@tailOffset_join 148 147 0 4 2 tail_148_147_131 tail_148_147_135) tail_148_147_137) tail_148_147_138) tail_148_147_140) tail_148_147_142) tail_148_147_143) tail_148_147_144) tail_148_147_145) tail_148_147_146)


private theorem noTail_149_133 : tailRange 149 133 = true := by decide +kernel


private theorem noTail_149_134 : tailRange 149 134 = true := by decide +kernel


private theorem noTail_149_135 : tailRange 149 135 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_136_134 : tailOffset 149 136 0 2 = true := by decide +kernel


private theorem noTail_149_136 : tailRange 149 136 = true := by
  have hn : 136-fourthFloor 149 136 = 2 := by decide +kernel
  exact ((tailRange_eq 149 136).trans (congrArg (tailOffset 149 136 0) hn)).trans tail_149_136_134


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_137_134 : tailOffset 149 137 0 3 = true := by decide +kernel


private theorem noTail_149_137 : tailRange 149 137 = true := by
  have hn : 137-fourthFloor 149 137 = 3 := by decide +kernel
  exact ((tailRange_eq 149 137).trans (congrArg (tailOffset 149 137 0) hn)).trans tail_149_137_134


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_138_134 : tailOffset 149 138 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_138_137 : tailOffset 149 138 3 1 = true := by decide +kernel


private theorem noTail_149_138 : tailRange 149 138 = true := by
  have hn : 138-fourthFloor 149 138 = 4 := by decide +kernel
  exact ((tailRange_eq 149 138).trans (congrArg (tailOffset 149 138 0) hn)).trans (@tailOffset_join 149 138 0 3 1 tail_149_138_134 tail_149_138_137)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_139_133 : tailOffset 149 139 0 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_139_134 : tailOffset 149 139 1 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_139_135 : tailOffset 149 139 2 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_139_136 : tailOffset 149 139 3 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_139_137 : tailOffset 149 139 4 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_139_138 : tailOffset 149 139 5 1 = true := by decide +kernel


private theorem noTail_149_139 : tailRange 149 139 = true := by
  have hn : 139-fourthFloor 149 139 = 6 := by decide +kernel
  exact ((tailRange_eq 149 139).trans (congrArg (tailOffset 149 139 0) hn)).trans (@tailOffset_join 149 139 0 5 1 (@tailOffset_join 149 139 0 4 1 (@tailOffset_join 149 139 0 3 1 (@tailOffset_join 149 139 0 2 1 (@tailOffset_join 149 139 0 1 1 tail_149_139_133 tail_149_139_134) tail_149_139_135) tail_149_139_136) tail_149_139_137) tail_149_139_138)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_140_134 : tailOffset 149 140 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_140_137 : tailOffset 149 140 3 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_140_139 : tailOffset 149 140 5 1 = true := by decide +kernel


private theorem noTail_149_140 : tailRange 149 140 = true := by
  have hn : 140-fourthFloor 149 140 = 6 := by decide +kernel
  exact ((tailRange_eq 149 140).trans (congrArg (tailOffset 149 140 0) hn)).trans (@tailOffset_join 149 140 0 5 1 (@tailOffset_join 149 140 0 3 2 tail_149_140_134 tail_149_140_137) tail_149_140_139)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_141_134 : tailOffset 149 141 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_141_138 : tailOffset 149 141 4 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_141_139 : tailOffset 149 141 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_141_140 : tailOffset 149 141 6 1 = true := by decide +kernel


private theorem noTail_149_141 : tailRange 149 141 = true := by
  have hn : 141-fourthFloor 149 141 = 7 := by decide +kernel
  exact ((tailRange_eq 149 141).trans (congrArg (tailOffset 149 141 0) hn)).trans (@tailOffset_join 149 141 0 6 1 (@tailOffset_join 149 141 0 5 1 (@tailOffset_join 149 141 0 4 1 tail_149_141_134 tail_149_141_138) tail_149_141_139) tail_149_141_140)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_142_134 : tailOffset 149 142 0 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_142_136 : tailOffset 149 142 2 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_142_138 : tailOffset 149 142 4 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_142_139 : tailOffset 149 142 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_142_140 : tailOffset 149 142 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_142_141 : tailOffset 149 142 7 1 = true := by decide +kernel


private theorem noTail_149_142 : tailRange 149 142 = true := by
  have hn : 142-fourthFloor 149 142 = 8 := by decide +kernel
  exact ((tailRange_eq 149 142).trans (congrArg (tailOffset 149 142 0) hn)).trans (@tailOffset_join 149 142 0 7 1 (@tailOffset_join 149 142 0 6 1 (@tailOffset_join 149 142 0 5 1 (@tailOffset_join 149 142 0 4 1 (@tailOffset_join 149 142 0 2 2 tail_149_142_134 tail_149_142_136) tail_149_142_138) tail_149_142_139) tail_149_142_140) tail_149_142_141)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_143_134 : tailOffset 149 143 0 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_143_137 : tailOffset 149 143 3 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_143_138 : tailOffset 149 143 4 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_143_139 : tailOffset 149 143 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_143_140 : tailOffset 149 143 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_143_141 : tailOffset 149 143 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_143_142 : tailOffset 149 143 8 1 = true := by decide +kernel


private theorem noTail_149_143 : tailRange 149 143 = true := by
  have hn : 143-fourthFloor 149 143 = 9 := by decide +kernel
  exact ((tailRange_eq 149 143).trans (congrArg (tailOffset 149 143 0) hn)).trans (@tailOffset_join 149 143 0 8 1 (@tailOffset_join 149 143 0 7 1 (@tailOffset_join 149 143 0 6 1 (@tailOffset_join 149 143 0 5 1 (@tailOffset_join 149 143 0 4 1 (@tailOffset_join 149 143 0 3 1 tail_149_143_134 tail_149_143_137) tail_149_143_138) tail_149_143_139) tail_149_143_140) tail_149_143_141) tail_149_143_142)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_144_134 : tailOffset 149 144 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_144_139 : tailOffset 149 144 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_144_140 : tailOffset 149 144 6 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_144_142 : tailOffset 149 144 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_144_143 : tailOffset 149 144 9 1 = true := by decide +kernel


private theorem noTail_149_144 : tailRange 149 144 = true := by
  have hn : 144-fourthFloor 149 144 = 10 := by decide +kernel
  exact ((tailRange_eq 149 144).trans (congrArg (tailOffset 149 144 0) hn)).trans (@tailOffset_join 149 144 0 9 1 (@tailOffset_join 149 144 0 8 1 (@tailOffset_join 149 144 0 6 2 (@tailOffset_join 149 144 0 5 1 tail_149_144_134 tail_149_144_139) tail_149_144_140) tail_149_144_142) tail_149_144_143)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_145_134 : tailOffset 149 145 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_145_139 : tailOffset 149 145 5 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_145_140 : tailOffset 149 145 6 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_145_141 : tailOffset 149 145 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_145_142 : tailOffset 149 145 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_145_143 : tailOffset 149 145 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_145_144 : tailOffset 149 145 10 1 = true := by decide +kernel


private theorem noTail_149_145 : tailRange 149 145 = true := by
  have hn : 145-fourthFloor 149 145 = 11 := by decide +kernel
  exact ((tailRange_eq 149 145).trans (congrArg (tailOffset 149 145 0) hn)).trans (@tailOffset_join 149 145 0 10 1 (@tailOffset_join 149 145 0 9 1 (@tailOffset_join 149 145 0 8 1 (@tailOffset_join 149 145 0 7 1 (@tailOffset_join 149 145 0 6 1 (@tailOffset_join 149 145 0 5 1 tail_149_145_134 tail_149_145_139) tail_149_145_140) tail_149_145_141) tail_149_145_142) tail_149_145_143) tail_149_145_144)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_129 : tailOffset 149 146 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_133 : tailOffset 149 146 4 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_135 : tailOffset 149 146 6 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_139 : tailOffset 149 146 10 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_140 : tailOffset 149 146 11 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_141 : tailOffset 149 146 12 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_143 : tailOffset 149 146 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_144 : tailOffset 149 146 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_146_145 : tailOffset 149 146 16 1 = true := by decide +kernel


private theorem noTail_149_146 : tailRange 149 146 = true := by
  have hn : 146-fourthFloor 149 146 = 17 := by decide +kernel
  exact ((tailRange_eq 149 146).trans (congrArg (tailOffset 149 146 0) hn)).trans (@tailOffset_join 149 146 0 16 1 (@tailOffset_join 149 146 0 15 1 (@tailOffset_join 149 146 0 14 1 (@tailOffset_join 149 146 0 12 2 (@tailOffset_join 149 146 0 11 1 (@tailOffset_join 149 146 0 10 1 (@tailOffset_join 149 146 0 6 4 (@tailOffset_join 149 146 0 4 2 tail_149_146_129 tail_149_146_133) tail_149_146_135) tail_149_146_139) tail_149_146_140) tail_149_146_141) tail_149_146_143) tail_149_146_144) tail_149_146_145)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_130 : tailOffset 149 147 0 5 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_135 : tailOffset 149 147 5 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_138 : tailOffset 149 147 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_139 : tailOffset 149 147 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_140 : tailOffset 149 147 10 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_142 : tailOffset 149 147 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_143 : tailOffset 149 147 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_144 : tailOffset 149 147 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_145 : tailOffset 149 147 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_147_146 : tailOffset 149 147 16 1 = true := by decide +kernel


private theorem noTail_149_147 : tailRange 149 147 = true := by
  have hn : 147-fourthFloor 149 147 = 17 := by decide +kernel
  exact ((tailRange_eq 149 147).trans (congrArg (tailOffset 149 147 0) hn)).trans (@tailOffset_join 149 147 0 16 1 (@tailOffset_join 149 147 0 15 1 (@tailOffset_join 149 147 0 14 1 (@tailOffset_join 149 147 0 13 1 (@tailOffset_join 149 147 0 12 1 (@tailOffset_join 149 147 0 10 2 (@tailOffset_join 149 147 0 9 1 (@tailOffset_join 149 147 0 8 1 (@tailOffset_join 149 147 0 5 3 tail_149_147_130 tail_149_147_135) tail_149_147_138) tail_149_147_139) tail_149_147_140) tail_149_147_142) tail_149_147_143) tail_149_147_144) tail_149_147_145) tail_149_147_146)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_130 : tailOffset 149 148 0 4 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_134 : tailOffset 149 148 4 3 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_137 : tailOffset 149 148 7 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_138 : tailOffset 149 148 8 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_139 : tailOffset 149 148 9 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_140 : tailOffset 149 148 10 2 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_142 : tailOffset 149 148 12 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_143 : tailOffset 149 148 13 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_144 : tailOffset 149 148 14 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_145 : tailOffset 149 148 15 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_146 : tailOffset 149 148 16 1 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tail_149_148_147 : tailOffset 149 148 17 1 = true := by decide +kernel


private theorem noTail_149_148 : tailRange 149 148 = true := by
  have hn : 148-fourthFloor 149 148 = 18 := by decide +kernel
  exact ((tailRange_eq 149 148).trans (congrArg (tailOffset 149 148 0) hn)).trans (@tailOffset_join 149 148 0 17 1 (@tailOffset_join 149 148 0 16 1 (@tailOffset_join 149 148 0 15 1 (@tailOffset_join 149 148 0 14 1 (@tailOffset_join 149 148 0 13 1 (@tailOffset_join 149 148 0 12 1 (@tailOffset_join 149 148 0 10 2 (@tailOffset_join 149 148 0 9 1 (@tailOffset_join 149 148 0 8 1 (@tailOffset_join 149 148 0 7 1 (@tailOffset_join 149 148 0 4 3 tail_149_148_130 tail_149_148_134) tail_149_148_137) tail_149_148_138) tail_149_148_139) tail_149_148_140) tail_149_148_142) tail_149_148_143) tail_149_148_144) tail_149_148_145) tail_149_148_146) tail_149_148_147)


private theorem tailChecked (b c x : ℕ) (hb : 148 ≤ b) (hB : b ≤ 149)
    (hc : thirdFloor b ≤ c) (hC : c < b) (hx : fourthFloor b c ≤ x) (hX : x < c) :
    tailCase b c x = false := by
  have h : tailRange b c = true := by
    interval_cases b <;> norm_num [thirdFloor] at hc <;> interval_cases c
    · exact noTail_148_135
    · exact noTail_148_136
    · exact noTail_148_137
    · exact noTail_148_138
    · exact noTail_148_139
    · exact noTail_148_140
    · exact noTail_148_141
    · exact noTail_148_142
    · exact noTail_148_143
    · exact noTail_148_144
    · exact noTail_148_145
    · exact noTail_148_146
    · exact noTail_148_147
    · exact noTail_149_133
    · exact noTail_149_134
    · exact noTail_149_135
    · exact noTail_149_136
    · exact noTail_149_137
    · exact noTail_149_138
    · exact noTail_149_139
    · exact noTail_149_140
    · exact noTail_149_141
    · exact noTail_149_142
    · exact noTail_149_143
    · exact noTail_149_144
    · exact noTail_149_145
    · exact noTail_149_146
    · exact noTail_149_147
    · exact noTail_149_148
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
    (hex : ∃ y ∈ A.erase 159, 148 ≤ y) (hlim : ∀ y ∈ A.erase 159, y ≤ 149) (hcard : A.card = 9) (_hsq : 87381 ≤ sqSum A)
    (hd : DistinctSums A) : False := by
  let U := A.erase 159
  have hUcard : U.card = 8 := by
    rw [show U = A.erase 159 from rfl, card_erase_of_mem h159, hcard]
  have hU : U.Nonempty := card_pos.mp (by omega)
  let b := U.max' hU
  have hb : b ∈ U := max'_mem U hU
  have hb149 : b ≤ 149 := hlim b hb
  obtain ⟨y,hy,hy148⟩ := hex
  have hUb (x : ℕ) (hx : x ∈ U) : x ≤ b := le_max' U x hx
  have part₁ : Disjoint ([159] : List ℕ).toFinset U ∧ ([159] : List ℕ).toFinset ∪ U = A := by
    have hpart : Disjoint ({159} : Finset ℕ) (A.erase 159) ∧
        ({159} : Finset ℕ) ∪ A.erase 159 = A :=
      ⟨disjoint_singleton_left.mpr (notMem_erase _ _), by rw [singleton_union, insert_erase h159]⟩
    simpa only [U, List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using hpart
  have hb148 : 148 ≤ b := hy148.trans (hUb y hy)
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
      (checkedThird b hb148 hb149) (fun z hz => by have := hVc z hz; omega)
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
      (checkedFourth b c hb148 hb149 hcFloor hcLt) (fun z hz => by have := hWd z hz; omega)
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
    (packingChecked b c d hb148 hb149 hcFloor hcLt hdFloor hdLt)
  have hhit := tailSearch_complete hd hpos 5 d (prefixMask [159,b,c,d] (5*(d-1)))
    (remainingSquares b c d) P R part₄.1 part₄.2 (prefixMask_sound _ nd₄ _) hRcard
    hRdata.2 (by omega) hneed
  have actual : tailCase b c d = true := by simp [tailCase, hbit, hhit]
  have hno := tailChecked b c d hb148 hb149 hcFloor hcLt hdFloor hdLt
  exact Bool.noConfusion (actual.symm.trans hno)

end ErdosOne159_148_149

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro A hA h159 hex hlim hcard hsq _ _
  by_contra h
  apply ErdosOne159_148_149.impossible hA h159 hex hlim hcard hsq
  intro S hS T hT hST
  by_contra hne
  exact h ⟨S,hS,T,hT,hne,hST⟩

