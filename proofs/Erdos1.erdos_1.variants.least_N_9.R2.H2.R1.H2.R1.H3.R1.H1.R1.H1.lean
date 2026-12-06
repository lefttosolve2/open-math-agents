import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @poyih (Codex)

/- The rank-growth recurrence is the one used in @alanglinais7's Erdős 1
   certificate (PR #157863). The interval search below uses the exact offsets
   of the already fixed largest elements to constrain the residual ranks. -/
namespace ErdosOne159SmallSecond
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
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

/-- Packed rows of the rank-growth recurrence, ten bits per entry. -/
private def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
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
private theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem rowsMono : every monoCheck 9 = true := by decide +kernel

private theorem expand_mono (r : ℕ) (hr : r ≤ 8) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ 2^r) : expand r i ≤ expand r j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    · have hs := every_spec (every_spec rowsMono (i := r) (by omega)) (i := j) (by omega)
      exact (ih (by omega) (by omega)).trans (Nat.le_of_ble_eq_true hs)

private theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact Nat.le_of_ble_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

private theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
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

private def total (f : Fin n → ℕ) : ℕ := (List.ofFn f).sum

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
private def freeze (f : Fin n → ℕ) : Fin n → ℕ :=
  let row := List.ofFn f
  fun i => row[i.val]?.getD 0

private theorem freeze_apply (f : Fin n → ℕ) (i : Fin n) : freeze f i = f i := by
  simp [freeze, List.getElem?_ofFn, i.isLt]

private theorem foldMax_le (l : List ℕ) (a b : ℕ) (ha : a ≤ b)
    (h : ∀ x ∈ l, x ≤ b) : l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (h x (by simp))) fun y hy => h y (by simp [hy])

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

private theorem raiseRank_le {A : Finset ℕ} (p : RankTest n) (hA : DistinctSums A)
    (hcard : A.card = p.residual) (h8 : A.card ≤ 8) (hw : ∀ x ∈ A, x ≤ p.width)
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
  exact max_le (by omega) (by omega)

private def lower (p : RankTest n) (lo hi : Fin n → ℕ) : Fin n → ℕ :=
  let hiTotal := total hi
  freeze (fun j => max (raiseRank p lo 0 (p.offsets j)) (p.cutoff - (hiTotal - hi j)))

private def upper (p : RankTest n) (lo hi : Fin n → ℕ) : Fin n → ℕ :=
  let loTotal := total lo
  freeze (fun j => min (hi j) (p.cutoff - (loTotal - lo j)))

private def update (f : Fin n → ℕ) (atIndex : Fin n) (a : ℕ) : Fin n → ℕ :=
  fun j => if j = atIndex then a else f j

/-- Split the widest surviving rank interval. A true result certifies that the
whole box is impossible. An exhausted search returns false. -/
private def closeBox (p : RankTest n) : ℕ → (Fin n → ℕ) → (Fin n → ℕ) → Bool
  | 0, _, _ => false
  | fuel+1, lo, hi =>
    if total lo ≤ p.cutoff ∧ p.cutoff ≤ total hi then
      let l := lower p lo hi
      let u := upper p lo hi
      if Nat.ble (total l) p.cutoff && Nat.ble p.cutoff (total u) &&
          (List.finRange n).all (fun j => Nat.ble (l j) (u j)) &&
          p.windows.all (fun h => Nat.ble (total (fun j => raiseRank p l h (p.offsets j)))
            (p.cutoff+h)) then
        let j := (List.finRange n).foldl
          (fun best i => if u best - l best < u i - l i then i else best) p.first
        if l j < u j then
          let mid := (l j + u j) / 2
          closeBox p fuel l (update u j mid) && closeBox p fuel (update l j (mid+1)) u
        else false
      else true
    else true

private theorem closeBox_false (p : RankTest n) (f : Fin n → ℕ) (hm : total f = p.cutoff)
    (hraise : ∀ lo : Fin n → ℕ, (∀ j, lo j ≤ f j) →
      (∀ j, raiseRank p lo 0 (p.offsets j) ≤ f j) ∧
      (∀ h ∈ p.windows, total (fun j => raiseRank p lo h (p.offsets j)) ≤ p.cutoff+h))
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
      simp only [lower, freeze_apply, max_le_iff]
      exact ⟨(hraise lo hlo).1 j, by omega⟩
    have hu : ∀ j, f j ≤ upper p lo hi j := by
      intro j
      have h := complement_le hlo j
      rw [hm] at h
      simp only [upper, freeze_apply, le_min_iff]
      exact ⟨hhi j, by omega⟩
    have hlh : (List.finRange n).all (fun j => Nat.ble (lower p lo hi j) (upper p lo hi j)) = true := by
      simp only [List.all_eq_true, Nat.ble_eq]
      exact fun j _ => (hl j).trans (hu j)
    have hw : p.windows.all (fun h => Nat.ble
        (total (fun j => raiseRank p (lower p lo hi) h (p.offsets j))) (p.cutoff+h)) = true := by
      simp only [List.all_eq_true, Nat.ble_eq]
      exact (hraise _ hl).2
    have htl : Nat.ble (total (lower p lo hi)) p.cutoff = true :=
      Nat.ble_eq_true_of_le (hm ▸ total_le hl)
    have htu : Nat.ble p.cutoff (total (upper p lo hi)) = true :=
      Nat.ble_eq_true_of_le (hm ▸ total_le hu)
    simp only [closeBox, if_pos hs, htl, htu, hlh, hw, Bool.true_and, if_pos rfl]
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
    rank (xs.toFinset ∪ R) t = ((offsets xs).map (fun x => rank R (t - x))).sum := by
  induction xs generalizing t with
  | nil => simp [offsets]
  | cons a xs ih =>
    simp only [List.nodup_cons, List.toFinset_cons, disjoint_insert_left] at hn hdis
    rw [List.toFinset_cons, Finset.insert_union, rank_insert (by simpa [hn.1,hdis.1]),
      ih hn.2 hdis.2 t, ih hn.2 hdis.2 (t-a)]
    simp only [offsets, List.map_append, List.sum_append, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, Nat.cast_add]
    congr 1 <;> ring

private def config (r m w : ℕ) (xs hs : List ℕ) : RankTest (offsets xs).length :=
  ⟨r, w, m, (fun i => (offsets xs)[i.val]), hs, ⟨0, offsets_pos xs⟩⟩

private def rankCheck (r m w : ℕ) (xs hs : List ℕ) : Bool :=
  closeBox (config r m w xs hs) 52 (fun _ => 0) (fun _ => 2^r)

private theorem rankCheck_sound {A R : Finset ℕ} (hd : DistinctSums A) (xs hs : List ℕ)
    (hn : xs.Nodup) (hdis : Disjoint xs.toFinset R) (hA : xs.toFinset ∪ R = A)
    (r m w : ℕ) (hr : R.card = r) (h8 : r ≤ 8) (hm : m ≤ 2^A.card)
    (cert : rankCheck r m w xs hs = true) (hw : ∀ x ∈ R, x ≤ w) : False := by
  have hsub : R ⊆ A := hA ▸ subset_union_right
  have hR : DistinctSums R := fun S hS T hT h => hd S (hS.trans hsub) T (hT.trans hsub) h
  obtain ⟨t, ht⟩ := exists_rank hd hm
  let p := config r m w xs hs
  have hsplit (v : ℤ) : total (fun j => rank R (v - p.offsets j)) = rank A v := by
    change (List.ofFn (fun j : Fin (offsets xs).length => rank R (v - (offsets xs)[j.val]))).sum = _
    rw [List.ofFn_getElem_eq_map, ← split_rank xs R hn hdis, hA]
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
      exact hh.trans (by simpa [ht] using window hd t h)) 52 (fun _ => 0) (fun _ => 2^r)
    (fun _ => Nat.zero_le _) (fun j => by simpa [hr] using rank_le R (t - p.offsets j))
  change rankCheck r m w xs hs = false at boxes
  exact Bool.noConfusion (cert.symm.trans boxes)

/-- A clear bit at position `center+d` records a signed subset-sum difference
`d` of the prefix. Only positions far enough from both endpoints are used. -/
private def center : ℕ := 1431

private def emptyMask : ℕ := (2^(2*center+1)-1) - 2^center

private def extendMask (F a : ℕ) : ℕ := F &&& (F <<< a) &&& (F >>> a)

private def MaskSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2*center → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = center + S.sum id

private theorem emptyMask_sound : MaskSound ∅ emptyMask := by
  intro j _ hj hbit
  simp only [sum_empty, Nat.add_zero] at hj
  have he : emptyMask = 2^(center+1) * (2^center-1) + (2^center-1) := by decide +kernel
  have hlt : 2^center-1 < 2^(center+1) := by decide +kernel
  rw [he, Nat.testBit_two_pow_mul_add _ hlt] at hbit
  have hj' : j = center := by
    split_ifs at hbit with h <;>
      simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hbit <;> omega
  exact ⟨∅, subset_rfl, ∅, subset_rfl, by simpa using hj'⟩

private theorem extendMask_sound {P : Finset ℕ} {F a : ℕ} (h : MaskSound P F) (ha : a ∉ P) :
    MaskSound (insert a P) (extendMask F a) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  have hle : a ≤ n := by omega
  simp only [extendMask, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    ge_iff_le, hle, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    rw [sum_insert (fun hx => ha (hS hx)), id_eq]
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    rw [sum_insert (fun hx => ha (hT hx)), id_eq]
    omega

private theorem mask_allows {A P : Finset ℕ} {F x : ℕ} (hd : DistinctSums A)
    (hsize : A.sum id ≤ center) (hP : P ⊆ A) (hF : MaskSound P F) (hxP : x ∉ P)
    (hxA : x ∈ A) : F.testBit (center-x) = true := by
  have hs := (sum_le_sum_of_subset (insert_subset_iff.mpr ⟨hxA,hP⟩) (f := id)).trans hsize
  rw [sum_insert hxP, id_eq] at hs
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (center-x) (by omega) (by omega) (by simpa using hb)
  have hS' : insert x S ⊆ A := insert_subset_iff.mpr ⟨hxA,hS.trans hP⟩
  have hSum : (insert x S).sum id = T.sum id := by
    rw [sum_insert (fun hy => hxP (hS hy)), id_eq]
    omega
  have eqST := hd _ hS' _ (hT.trans hP) hSum
  exact hxP (hT (eqST ▸ mem_insert_self x S))

/-- Remove the lowest set bit. The removed power of two is no larger than
any power of two whose bit was set in the input. -/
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
          simp [Nat.testBit_and, Nat.testBit_succ, hdiv]
      by_cases hi : i = 0
      · right; simp [he,hi]
      · left
        have hbit : b.testBit i = true := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
          simpa only [Nat.testBit_succ, show (b+1)/2=b/2 by omega] using hb
        exact ⟨he ▸ hbit, by rw [he]; have := Nat.two_pow_pos i; omega⟩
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
          simp only [Nat.testBit_and, Nat.testBit_succ, h1, h2,
            show 2 * ((k+1) &&& k) / 2 = (k+1) &&& k by omega]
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
private def decodeTable : ℕ := 0x5152145360159a5479618016849b23558a7a2c625d815a176f853c9c1a249656438b077b722d47634f5e7782885b6d1841704d863f3d8f9d911b36259f97205793446a8c1d080b7c3873322e27480e640050135f99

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
        | succ j => simp only [Nat.testBit_and, Nat.testBit_succ, show (b+1)/2=k+1 by omega,
            show b/2=k from rfl, show 2*((k+1) &&& k)/2=(k+1) &&& k by omega]
      exact ⟨i+1, by rw [pow_succ, he, ← hi]; omega⟩

/-- Traverse options from largest element to smallest. Since the square
bound is monotone in that element, we can stop when the bound fails. -/
private def scan (hi need k : ℕ) (next : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, bits => !(bits == 0)
  | fuel+1, bits =>
    if bits == 0 then false else
      let rest := bits &&& (bits-1)
      let x := hi - 1 - decode (bits-rest)
      if Nat.ble need (k*x*x) then next x || scan hi need k next fuel rest else false

private theorem scan_complete {hi need k : ℕ} {next : ℕ → Bool} {i x : ℕ}
    (hi160 : hi ≤ 160) (hix : i+x = hi-1) (hneed : need ≤ k*x*x) (hx : next x = true)
    (fuel bits : ℕ) (hb : bits.testBit i = true) : scan hi need k next fuel bits = true := by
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
      have hdecode : decode (b+1-rest) = j := by
        rw [show b+1-rest = 2^j from hj]
        exact decode_pow ⟨j,hj160⟩
      have hbig : x ≤ hi-1-j := by omega
      have hcap : Nat.ble need (k*(hi-1-j)*(hi-1-j)) = true :=
        Nat.ble_eq_true_of_le (hneed.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbig) hbig))
      have hzero : (b+1 == 0) = false := by simp
      simp only [scan, hzero, Bool.false_eq_true, if_false, Nat.add_sub_cancel, hdecode, hcap, if_true]
      rcases hbit with h | h
      · have hr : rest.testBit i = true := h.1
        rw [ih _ hr, Bool.or_true]
      · have he : j = i := by
          exact le_antisymm hji ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (h.symm.trans hj).le)
        have hval : hi-1-j = x := by omega
        simp [hval,hx]

private def options (F hi : ℕ) : ℕ := (F >>> (center-(hi-1))) &&& (2^(hi-1)-1)

private theorem options_bit {F hi x : ℕ} (hx : 0 < x) (hxi : x < hi) (hh : hi ≤ 160)
    (hb : F.testBit (center-x) = true) : (options F hi).testBit (hi-1-x) = true := by
  have he : center - (hi-1) + (hi-1-x) = center-x := by unfold center; omega
  simp [options, Nat.testBit_and, Nat.testBit_shiftRight, he, hb,
    show hi-1-x < hi-1 by omega]

private def searchTail : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, need => need == 0
  | k+1, hi, F, need =>
    scan hi need (k+1) (fun x =>
      if k == 0 then true else searchTail k x (extendMask F x) (need-x*x)) 160 (options F hi)

private def sqSum (R : Finset ℕ) : ℕ := ∑ x ∈ R, x^2

private theorem searchTail_complete {A : Finset ℕ} (hd : DistinctSums A)
    (hs : A.sum id ≤ center) (hpositive : ∀ x ∈ A, 0 < x)
    (k hi F need : ℕ) (P R : Finset ℕ) (hP : P ⊆ A) (hR : R ⊆ A)
    (hdis : Disjoint P R) (hF : MaskSound P F) (hcard : R.card = k)
    (hle : ∀ z ∈ R, z < hi) (hhi : hi ≤ 160) (hq : need ≤ sqSum R) :
    searchTail k hi F need = true := by
  induction k generalizing hi F need P R with
  | zero =>
    have he := card_eq_zero.mp hcard
    simp [searchTail, show need = 0 by simpa [he,sqSum] using hq]
  | succ k ih =>
    have hn : R.Nonempty := card_pos.mp (by omega)
    let x := R.max' hn
    have hx : x ∈ R := max'_mem R hn
    have hxP : x ∉ P := fun hc => disjoint_left.mp hdis hc hx
    have hxi := hle x hx
    have hp := hpositive x (hR hx)
    have hf := mask_allows hd hs hP hF hxP (hR hx)
    have hc : sqSum R ≤ (k+1)*x*x := by
      calc
        sqSum R ≤ ∑ _z ∈ R, x*x := by
          apply sum_le_sum
          intro z hz
          rw [pow_two]
          exact Nat.mul_le_mul (le_max' R z hz) (le_max' R z hz)
        _ = _ := by simp [hcard, Nat.mul_assoc]
    rw [searchTail]
    apply scan_complete (i := hi-1-x) (x := x) hhi (by omega) (hq.trans hc) _
      160 _ (options_bit hp hxi hhi hf)
    by_cases hk : k = 0
    · simp [hk]
    · have hrest : (R.erase x).card = k := by rw [card_erase_of_mem hx, hcard]; omega
      have hlt (z : ℕ) (hz : z ∈ R.erase x) : z < x :=
        lt_of_le_of_ne (le_max' R z (mem_of_mem_erase hz)) (mem_erase.mp hz).1
      have hsum : sqSum (R.erase x) + x*x = sqSum R := by
        simpa only [sqSum,pow_two] using sum_erase_add R (fun z => z^2) hx
      have hd' : Disjoint (insert x P) (R.erase x) :=
        disjoint_insert_left.mpr ⟨notMem_erase _ _, hdis.mono_right (erase_subset _ _)⟩
      have hnext := ih x (extendMask F x) (need-x*x) (insert x P) (R.erase x)
        (insert_subset_iff.mpr ⟨hR hx,hP⟩) ((erase_subset _ _).trans hR) hd'
        (extendMask_sound hF hxP) hrest hlt (hxi.le.trans hhi) (by omega)
      simpa [hk] using hnext

private def thirdFloor (b : ℕ) : ℕ := if b = 143 then 142 else 141
private def thirdCut (b : ℕ) : ℕ := if b = 143 then 181 else 185
private def thirdWindows (b : ℕ) : List ℕ := [thirdFloor b-1,b,159]

private def fourthFloor : ℕ → ℕ → ℕ
  | 143,142 => 139
  | 144,141 => 140
  | 144,142 => 138
  | 144,143 => 136
  | 145,141 => 138
  | 145,142 => 136
  | 145,143 => 134
  | 145,144 => 133
  | _,_ => 0

private def fourthCut : ℕ → ℕ → ℕ
  | 143,142 => 179
  | 144,141 => 186
  | 144,142 => 181
  | 144,143 => 186
  | 145,141 => 186
  | 145,142 => 185
  | 145,143 => 187
  | 145,144 => 189
  | _,_ => 0

private def fourthWindows (b c : ℕ) : List ℕ :=
  [fourthFloor b c - 1, c, b, 159, b+c-159, 159-c, 159-b]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rank_second : rankCheck 8 182 142 [159] [142,159] = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rank_third (b : ℕ) (hb : 143 ≤ b) (hB : b ≤ 145) :
    rankCheck 7 (thirdCut b) (thirdFloor b-1) [159,b] (thirdWindows b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rank_fourth (b c : ℕ) (hb : 143 ≤ b) (hB : b ≤ 145)
    (hc : thirdFloor b ≤ c) (hC : c < b) :
    rankCheck 6 (fourthCut b c) (fourthFloor b c-1) [159,b,c] (fourthWindows b c) = true := by
  interval_cases b <;> norm_num [thirdFloor] at hc <;>
    interval_cases c <;> decide +kernel

private theorem thirdCut_le (b : ℕ) : thirdCut b ≤ 512 := by
  unfold thirdCut; split <;> decide

private theorem fourthCut_le (b c : ℕ) (hb : 143 ≤ b) (hB : b ≤ 145)
    (hc : thirdFloor b ≤ c) (hC : c < b) : fourthCut b c ≤ 512 := by
  interval_cases b <;> norm_num [thirdFloor] at hc <;>
    interval_cases c <;> decide

private def prefixMask : List ℕ → ℕ
  | [] => emptyMask
  | a :: xs => extendMask (prefixMask xs) a

private theorem prefixMask_sound (xs : List ℕ) (h : xs.Nodup) :
    MaskSound xs.toFinset (prefixMask xs) := by
  induction xs with
  | nil => exact emptyMask_sound
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    simpa only [prefixMask, List.toFinset_cons] using
      extendMask_sound (ih ht) (a := a) (by simpa using ha)

private def remainingSquares (b c d : ℕ) : ℕ := 87381 - (159^2+b^2+c^2+d^2)

private def tailCase (b c d : ℕ) : Bool :=
  (prefixMask [159,b,c]).testBit (center-d) &&
    searchTail 5 d (prefixMask [159,b,c,d]) (remainingSquares b c d)

private def tailRange (b c : ℕ) : Bool :=
  every (fun i => !tailCase b c (fourthFloor b c+i)) (c-fourthFloor b c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem tail_checked (b c : ℕ) (hb : 143 ≤ b) (hB : b ≤ 145)
    (hc : thirdFloor b ≤ c) (hC : c < b) : tailRange b c = true := by
  interval_cases b <;> norm_num [thirdFloor] at hc <;>
    interval_cases c <;> decide +kernel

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
    (hlim : ∀ y ∈ A.erase 159, y ≤ 145) (hcard : A.card = 9) (hsq : 87381 ≤ sqSum A)
    (hd : DistinctSums A) : False := by
  let U := A.erase 159
  have hUcard : U.card = 8 := by
    rw [show U = A.erase 159 from rfl, card_erase_of_mem h159, hcard]
  have hU : U.Nonempty := card_pos.mp (by omega)
  let b := U.max' hU
  have hb : b ∈ U := max'_mem U hU
  have hb145 : b ≤ 145 := hlim b hb
  have hUb (x : ℕ) (hx : x ∈ U) : x ≤ b := le_max' U x hx
  have part₁ : Disjoint ([159] : List ℕ).toFinset U ∧ ([159] : List ℕ).toFinset ∪ U = A := by
    simpa using append_partition (xs := []) (R := A) (by simp) (by simp) h159
  have hb143 : 143 ≤ b := by
    by_contra hc
    exact rankCheck_sound hd [159] [142,159] (by decide) part₁.1 part₁.2 8 182 142
      hUcard (by decide) (by rw [hcard]; decide) rank_second (fun z hz => by have := hUb z hz; omega)
  let V := U.erase b
  have hVdata := erase_data U hb hUb
  have hVcard : V.card = 7 := by have hh : V.card+1 = U.card := hVdata.1; omega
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
      (rank_third b hb143 hb145) (fun z hz => by have := hVc z hz; omega)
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
      (by rw [hcard]; exact fourthCut_le b c hb143 hb145 hcFloor hcLt)
      (rank_fourth b c hb143 hb145 hcFloor hcLt) (fun z hz => by have := hWd z hz; omega)
  let R := W.erase d
  have hRdata := erase_data W hdW hWd
  have hRcard : R.card = 5 := by have hh : R.card+1 = W.card := hRdata.1; omega
  let P := [159,b,c,d].toFinset
  let P₃ := [159,b,c].toFinset
  have part₄ : Disjoint P R ∧ P ∪ R = A :=
    append_partition (xs := [159,b,c]) part₃.1 part₃.2 hdW
  have hP : P ⊆ A := part₄.2 ▸ subset_union_left
  have hR : R ⊆ A := part₄.2 ▸ subset_union_right
  have hsize : A.sum id ≤ center := by
    unfold center
    calc
      A.sum id ≤ A.card • (159 : ℕ) :=
        sum_le_card_nsmul _ _ _ (fun x hx => (mem_Icc.mp (hA hx)).2)
      _ = 1431 := by simp [hcard]
  have hpos (x : ℕ) (hx : x ∈ A) : 0 < x := (mem_Icc.mp (hA hx)).1
  have hdP : d ∉ P₃ := fun h => disjoint_left.mp part₃.1 h hdW
  have hdA : d ∈ A := (show W ⊆ A from part₃.2 ▸ subset_union_right) hdW
  have hP₃ : P₃ ⊆ A := part₃.2 ▸ subset_union_left
  have hbit := mask_allows hd hsize hP₃ (prefixMask_sound _ nd₃) hdP hdA
  have hanb : 159 ≠ b := by omega
  have hanc : 159 ≠ c := by omega
  have hand : 159 ≠ d := by omega
  have hbnc : b ≠ c := by omega
  have hbnd : b ≠ d := by omega
  have hcnd : c ≠ d := by omega
  have nd₄ : [159,b,c,d].Nodup := by simp [hanb,hanc,hand,hbnc,hbnd,hcnd]
  have hsqP : sqSum P = 159^2+b^2+c^2+d^2 := by
    simp [P, sqSum, hanb,hanc,hand,hbnc,hbnd,hcnd, Nat.add_assoc]
  have hsqPR : sqSum A = sqSum P + sqSum R := by
    rw [← part₄.2]; exact sum_union part₄.1
  have hneed : remainingSquares b c d ≤ sqSum R := by
    unfold remainingSquares
    omega
  have hhit := searchTail_complete hd hsize hpos 5 d (prefixMask [159,b,c,d])
    (remainingSquares b c d) P R hP hR part₄.1 (prefixMask_sound _ nd₄) hRcard
    hRdata.2 (by omega) hneed
  have actual : tailCase b c d = true := by simp [tailCase, hbit, hhit]
  have hcapped := tail_checked b c hb143 hb145 hcFloor hcLt
  have hno := every_spec hcapped (i := d-fourthFloor b c) (by omega)
  simp only [Bool.not_eq_true, show fourthFloor b c + (d-fourthFloor b c) = d by omega] at hno
  exact Bool.noConfusion (actual.symm.trans hno)

end ErdosOne159SmallSecond

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro A hA h159 hlim hcard hsq _ _
  by_contra h
  apply ErdosOne159SmallSecond.impossible hA h159 hlim hcard hsq
  intro S hS T hT hST
  by_contra hne
  exact h ⟨S,hS,T,hT,hne,hST⟩
