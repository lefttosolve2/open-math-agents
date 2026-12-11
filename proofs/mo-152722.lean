import OMAStatements.S_mo_152722

namespace P

open OMA.S_mo_152722

inductive St | nil | cons (l u : ℕ) (r : St)

def maxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def minN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

def shift (w : ℕ) : ℕ → St → Option St
  | _, .nil => some .nil
  | a, .cons l u r =>
    cond (Nat.blt a u) ((shift w (Nat.add a w) r).map (.cons (maxN l a) u)) none

def kids (w : ℕ) : ℕ → St → List St
  | a, .nil => [.cons a (Nat.add a w) .nil]
  | a, .cons l u r =>
    let a' := Nat.add a w
    let rest := cond (Nat.blt l a') ((kids w a' r).map (.cons l (minN u a'))) []
    match shift w a' (.cons l u r) with
    | some sh => .cons a a' sh :: rest
    | none => rest

def cmpN (a b : ℕ) : Ordering := cond (Nat.blt a b) .lt (cond (Nat.blt b a) .gt .eq)

def cmpSt : St → St → Ordering
  | .nil, .nil => .eq
  | .nil, .cons .. => .lt
  | .cons .., .nil => .gt
  | .cons l₁ u₁ r₁, .cons l₂ u₂ r₂ =>
    match cmpN l₁ l₂ with
    | .eq => match cmpN u₁ u₂ with | .eq => cmpSt r₁ r₂ | o => o
    | o => o

def merge (l₁ : List St) : List St → List St :=
  List.rec (fun l₂ => l₂)
    (fun a as ih₁ => List.rec (a :: as)
      (fun b bs ih₂ =>
        match cmpSt a b with
        | .lt => a :: ih₁ (b :: bs)
        | .eq => a :: ih₁ bs
        | .gt => b :: ih₂)) l₁

def mp : List (List St) → List (List St)
  | a :: b :: r => merge a b :: mp r
  | r => r

def msort : ℕ → List (List St) → List St
  | 0, rs => rs.flatten
  | n + 1, rs => msort n (mp rs)

def DD : ℕ := 166966608033225

def step (h : ℕ) (L : List St) : List St :=
  msort 12 ((L.flatMap (kids (Nat.div DD (Nat.add (Nat.mul 2 h) 3)) 0)).map ([·]))

def bfs : ℕ → ℕ → List St → List St
  | 0, _, L => L
  | n + 1, h, L => bfs n (Nat.succ h) (step h L)

lemma maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN; cases h : Nat.ble a b
  · simp [max_def, show ¬ a ≤ b from fun c => by simp [Nat.ble_eq_true_of_le c] at h]
  · simp [Nat.le_of_ble_eq_true h]

lemma minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN; cases h : Nat.ble a b
  · simp [min_def, show ¬ a ≤ b from fun c => by simp [Nat.ble_eq_true_of_le c] at h]
  · simp [Nat.le_of_ble_eq_true h]

lemma cmpN_eq {a b : ℕ} (h : cmpN a b = .eq) : a = b := by
  unfold cmpN at h
  cases h1 : Nat.blt a b <;> cases h2 : Nat.blt b a <;> simp_all
  have : ¬ a < b := fun c => by rw [← Nat.blt_eq] at c; simp_all
  have : ¬ b < a := fun c => by rw [← Nat.blt_eq] at c; simp_all
  omega

lemma cmpSt_eq : ∀ {a b : St}, cmpSt a b = .eq → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h | .cons .., .nil, h => by cases h
  | .cons l₁ u₁ r₁, .cons l₂ u₂ r₂, h => by
    simp only [cmpSt] at h
    cases h1 : cmpN l₁ l₂ <;> rw [h1] at h <;> try cases h
    cases h2 : cmpN u₁ u₂ <;> rw [h2] at h <;> try cases h
    rw [cmpN_eq h1, cmpN_eq h2, cmpSt_eq h]

lemma mem_merge : ∀ {l₁ l₂ : List St} {z : St}, z ∈ l₁ ∨ z ∈ l₂ → z ∈ merge l₁ l₂
  | [], _, _, h => h.resolve_left (by simp)
  | a :: as, [], _, h => h.resolve_right (by simp)
  | a :: as, b :: bs, z, h => by
    change z ∈ match cmpSt a b with
      | .lt => a :: merge as (b :: bs) | .eq => a :: merge as bs | .gt => b :: merge (a :: as) bs
    cases hc : cmpSt a b <;> rcases h with h | h
    · exact (List.mem_cons.1 h).elim (by rintro rfl; exact .head _) (fun h => .tail _ (mem_merge (.inl h)))
    · exact .tail _ (mem_merge (.inr h))
    · exact (List.mem_cons.1 h).elim (by rintro rfl; exact .head _) (fun h => .tail _ (mem_merge (.inl h)))
    · exact (List.mem_cons.1 h).elim (by rintro rfl; rw [cmpSt_eq hc]; exact .head _)
        (fun h => .tail _ (mem_merge (.inr h)))
    · exact .tail _ (mem_merge (.inl h))
    · exact (List.mem_cons.1 h).elim (by rintro rfl; exact .head _) (fun h => .tail _ (mem_merge (.inr h)))

lemma mem_mp : ∀ {rs : List (List St)} {z : St}, (∃ r ∈ rs, z ∈ r) → ∃ r ∈ mp rs, z ∈ r
  | [], _, ⟨_, h, _⟩ => by cases h
  | [_], _, h => h
  | a :: b :: rs, z, ⟨r, hr, hz⟩ => by
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact ⟨merge r b, .head _, mem_merge (.inl hz)⟩
    · exact ⟨merge a r, .head _, mem_merge (.inr hz)⟩
    · obtain ⟨r', h1, h2⟩ := mem_mp ⟨r, hr, hz⟩
      exact ⟨r', .tail _ h1, h2⟩

lemma mem_msort : ∀ {n : ℕ} {rs : List (List St)} {z : St}, (∃ r ∈ rs, z ∈ r) → z ∈ msort n rs
  | 0, _, _, h => List.mem_flatten.2 h
  | n + 1, rs, _, h => mem_msort (n := n) (rs := mp rs) (mem_mp h)

def Cell (x : ℕ → ℝ) (m k l u : ℕ) : Prop :=
  ∃ i ∈ Finset.Icc 1 m, ⌊(m : ℝ) * x i⌋ = k ∧ (l : ℝ) ≤ DD * x i ∧ (DD : ℝ) * x i < u

def Holds (x : ℕ → ℝ) (m : ℕ) : ℕ → St → Prop
  | k, .nil => 2 * k ≤ m
  | k, .cons l u r => Cell x m k l u ∧ Holds x m (k + 1) r

def ShiftOk (x : ℕ → ℝ) (m w k : ℕ) : St → Prop
  | .nil => True
  | .cons l u _ => Cell x m k (max l ((k + 1) * w)) u

lemma holds_bound {x : ℕ → ℝ} {m k : ℕ} : ∀ {s : St}, Holds x m k s → 2 * k ≤ m
  | .nil, h => h
  | .cons _ _ _, ⟨_, hr⟩ => by have := holds_bound hr; omega

lemma w_pos_of {m w : ℕ} (hw : (m + 2) * w = DD) : (0 : ℝ) < w := by
  exact_mod_cast Nat.pos_of_ne_zero fun h => by simp [h, DD] at hw

lemma next_cell {m k w : ℕ} {y : ℝ} (hk : 2 * (k + 1) ≤ m) (hw : (m + 2) * w = DD)
    (hy : ⌊(m : ℝ) * y⌋ = k) :
    ((DD : ℝ) * y < ((k + 1) * w : ℕ) → ⌊((m + 2 : ℕ) : ℝ) * y⌋ = k) ∧
    ((((k + 1) * w : ℕ) : ℝ) ≤ DD * y → ⌊((m + 2 : ℕ) : ℝ) * y⌋ = ((k + 1 : ℕ) : ℤ)) := by
  have hw0 := w_pos_of hw
  have hD : (DD : ℝ) = ((m : ℝ) + 2) * w := by exact_mod_cast hw.symm
  rw [Int.floor_eq_iff] at hy; push_cast at hy
  have hkm : (2 : ℝ) * ((k : ℝ) + 1) ≤ m := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hy0 : 0 ≤ y := by nlinarith
  constructor <;> intro h <;> rw [Int.floor_eq_iff] <;> push_cast at h ⊢ <;> rw [hD] at h
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith [mul_lt_mul_of_pos_left hy.2 (show (0 : ℝ) < m + 2 by linarith)]⟩

lemma cover {x : ℕ → ℝ} {n : ℕ} (hs : Spread x n) {c : ℕ} (hc : c < n) :
    ∃ i ∈ Finset.Icc 1 n, ⌊(n : ℝ) * x i⌋ = c := by
  have hnn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ ⌊(n : ℝ) * x i⌋ := fun i hi =>
    Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (hs.1 i hi).1)
  obtain ⟨i, hi, he⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun i _ => (⌊(n : ℝ) * x i⌋).toNat)
    (fun i hi => Finset.mem_range.2 (by
      have := (hs.1 i hi).2; have := hnn i hi
      have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : ⌊(n : ℝ) * x i⌋ < n := by rw [Int.floor_lt]; push_cast; nlinarith
      omega))
    (fun a₁ a₂ h₁ h₂ he => hs.2 a₁ h₁ a₂ h₂ (by have := hnn a₁ h₁; have := hnn a₂ h₂; omega))
    (by simp) c (Finset.mem_range.2 hc)
  exact ⟨i, hi, by have := hnn i hi; omega⟩

lemma new_cell {x : ℕ → ℝ} {m w k : ℕ} (hw : (m + 2) * w = DD) (hs : Spread x (m + 2))
    (hk : k < m + 2) : Cell x (m + 2) k (k * w) ((k + 1) * w) := by
  obtain ⟨i, hi, hfi⟩ := cover hs hk
  have hw0 := w_pos_of hw
  have hD : (DD : ℝ) = ((m + 2 : ℕ) : ℝ) * w := by exact_mod_cast hw.symm
  have hf := Int.floor_eq_iff.1 hfi
  refine ⟨i, hi, hfi, ?_, ?_⟩ <;> (push_cast at hf ⊢; rw [hD]; push_cast; nlinarith)

lemma shift_holds {x : ℕ → ℝ} {m w : ℕ} (hw : (m + 2) * w = DD) (hs : Spread x (m + 2)) :
    ∀ {k : ℕ} {s : St}, Holds x m k s → ShiftOk x m w k s →
    ∃ sh, shift w ((k + 1) * w) s = some sh ∧ Holds x (m + 2) (k + 1) sh
  | k, .nil, hH, _ => ⟨.nil, rfl, by simp [Holds] at hH ⊢; omega⟩
  | k, .cons l u r, ⟨_, hr⟩, ⟨i, hi, hfi, hli, hui⟩ => by
    have hk : 2 * (k + 1) ≤ m := holds_bound hr
    have hge : (((k + 1) * w : ℕ) : ℝ) ≤ DD * x i :=
      le_trans (by exact_mod_cast le_max_right l _) hli
    have hbu : (k + 1) * w < u := by exact_mod_cast lt_of_le_of_lt hge hui
    have hfi' := (next_cell hk hw hfi).2 hge
    have hi' : i ∈ Finset.Icc 1 (m + 2) := by simp at hi ⊢; omega
    have hnext : ShiftOk x m w (k + 1) r := by
      cases r with
      | nil => trivial
      | cons l' u' r' =>
        obtain ⟨⟨j, hj, hfj, hlj, huj⟩, hr'⟩ := hr
        refine ⟨j, hj, hfj, ?_, huj⟩
        have hge' : (((k + 1 + 1) * w : ℕ) : ℝ) ≤ DD * x j := by
          by_contra hlt
          have hj' : j ∈ Finset.Icc 1 (m + 2) := by simp at hj ⊢; omega
          have hfj' := (next_cell (holds_bound hr') hw hfj).1 (lt_of_not_ge hlt)
          have hij := hs.2 i hi' j hj' (hfi'.trans hfj'.symm)
          rw [hij, hfj] at hfi; omega
        rw [Nat.cast_max]; exact max_le hlj hge'
    obtain ⟨sh', hsh', hHr'⟩ := shift_holds hw hs hr hnext
    have heq : Nat.add ((k + 1) * w) w = (k + 1 + 1) * w := by change (k + 1) * w + w = _; ring
    refine ⟨.cons (maxN l ((k + 1) * w)) u sh', ?_, ⟨i, hi', hfi', by rwa [maxN_eq], hui⟩, hHr'⟩
    simp only [shift, heq, hsh']
    rw [show Nat.blt ((k + 1) * w) u = true by rw [Nat.blt_eq]; exact hbu]; rfl

lemma kids_holds {x : ℕ → ℝ} {m w : ℕ} (hw : (m + 2) * w = DD) (hs : Spread x (m + 2)) :
    ∀ {k : ℕ} {s : St}, Holds x m k s →
    ∃ s' ∈ kids w (k * w) s, Holds x (m + 2) k s'
  | k, .nil, hH => by
    have hk : 2 * k ≤ m := hH
    have heq : Nat.add (k * w) w = (k + 1) * w := by change k * w + w = _; ring
    refine ⟨.cons (k * w) (Nat.add (k * w) w) .nil, .head _, ?_, by simp [Holds]; omega⟩
    rw [heq]; exact new_cell hw hs (by omega)
  | k, .cons l u r, hH => by
    obtain ⟨⟨i, hi, hfi, hli, hui⟩, hr⟩ := hH
    have hk : 2 * (k + 1) ≤ m := holds_bound hr
    have heq : Nat.add (k * w) w = (k + 1) * w := by change k * w + w = _; ring
    by_cases hlt : (DD : ℝ) * x i < ((k + 1) * w : ℕ)
    · have hbl : l < (k + 1) * w := by exact_mod_cast lt_of_le_of_lt hli hlt
      obtain ⟨s', hs', hHs'⟩ := kids_holds hw hs hr
      have hi' : i ∈ Finset.Icc 1 (m + 2) := by simp at hi ⊢; omega
      refine ⟨.cons l (minN u ((k + 1) * w)) s', ?_, ⟨i, hi', (next_cell hk hw hfi).1 hlt, hli, ?_⟩, hHs'⟩
      · simp only [kids, heq]
        rw [show Nat.blt l ((k + 1) * w) = true by rw [Nat.blt_eq]; exact hbl]
        simp only [cond_true]
        have hm : St.cons l (minN u ((k + 1) * w)) s' ∈
            (kids w ((k + 1) * w) r).map (St.cons l (minN u ((k + 1) * w))) :=
          List.mem_map.2 ⟨s', hs', rfl⟩
        cases shift w ((k + 1) * w) (.cons l u r)
        · exact hm
        · exact .tail _ hm
      · rw [minN_eq]; push_cast at hlt ⊢; exact lt_min hui hlt
    · obtain ⟨sh, hsh, hHsh⟩ := shift_holds hw hs (s := .cons l u r) ⟨⟨i, hi, hfi, hli, hui⟩, hr⟩
        ⟨i, hi, hfi, by rw [Nat.cast_max]; exact max_le hli (le_of_not_gt hlt), hui⟩
      refine ⟨.cons (k * w) ((k + 1) * w) sh, ?_, new_cell hw hs (by omega), hHsh⟩
      simp only [kids, heq, hsh]; exact .head _

lemma hdiv : ∀ h < 19, (2 * h + 3) * (DD / (2 * h + 3)) = DD := by decide +kernel

lemma bfs_holds {x : ℕ → ℝ} (hx : ∀ h < 19, Spread x (2 * h + 3)) :
    ∀ {n h : ℕ} {L : List St}, h + n ≤ 19 → (∃ s ∈ L, Holds x (2 * h + 1) 0 s) →
      ∃ s ∈ bfs n h L, Holds x (2 * (h + n) + 1) 0 s
  | 0, _, _, _, hL => hL
  | n + 1, h, L, hn, ⟨s, hs, hH⟩ => by
    have hh : h < 19 := by omega
    obtain ⟨s', hs', hH'⟩ := kids_holds (m := 2 * h + 1) (hdiv h hh) (hx h hh) hH
    simp only [zero_mul] at hs'
    have hm : s' ∈ step h L := mem_msort
      ⟨[s'], List.mem_map.2 ⟨s', List.mem_flatMap.2 ⟨s, hs, hs'⟩, rfl⟩, .head _⟩
    have hH'' : Holds x (2 * (h + 1) + 1) 0 s' := by
      rwa [show 2 * h + 1 + 2 = 2 * (h + 1) + 1 by ring] at hH'
    obtain ⟨s'', h1, h2⟩ := bfs_holds hx (n := n) (h := h + 1) (by omega) ⟨s', hm, hH''⟩
    exact ⟨s'', h1, by rwa [show h + 1 + n = h + (n + 1) by ring] at h2⟩

lemma bfs_empty : bfs 19 0 [.nil] = [] := by decide +kernel

def wp : List (ℕ × ℕ) :=
  [(1, 74), (271, 918), (115, 551), (495, 1178), (55, 378), (199, 550), (56, 783), (433, 1674),
   (328, 703), (227, 2146), (73, 222), (113, 638), (799, 2046), (95, 2146), (272, 1155),
   (361, 814), (323, 2590), (23, 74)]

def ws : List (ℕ × ℕ) := (1, 2) :: wp.flatMap fun p => [p, (p.2 - p.1, p.2)]

noncomputable def xw (i : ℕ) : ℝ :=
  let p := ws.getD (i - 1) (0, 1); (p.1 : ℝ) / (p.2 : ℝ)

lemma w_ok :
    (∀ i < 37, (ws.getD i (0, 1)).1 < (ws.getD i (0, 1)).2) ∧
    ∀ h < 19, ((List.range (2 * h + 1)).map fun i =>
      let p := ws.getD i (0, 1); (2 * h + 1) * p.1 / p.2).Nodup := by
  decide +kernel

lemma floor_frac (n a d : ℕ) : ⌊(n : ℝ) * ((a : ℝ) / (d : ℝ))⌋ = ((n * a / d : ℕ) : ℤ) := by
  have e : (n : ℝ) * ((a : ℝ) / (d : ℝ)) = ((n * a : ℕ) : ℝ) / (d : ℕ) := by push_cast; ring
  rw [e, Int.floor_div_natCast, Int.floor_natCast]; rfl

lemma main_proof :
    IsGreatest {N : ℕ | Odd N ∧ ∃ x : ℕ → ℝ, ∀ n ∈ Finset.Icc 1 N, Odd n → Spread x n} 37 := by
  refine ⟨⟨⟨18, by norm_num⟩, xw, fun n hn ⟨k, hk⟩ => ?_⟩, ?_⟩
  · subst hk; simp at hn
    refine ⟨fun i hi => ?_, fun i hi j hj he => ?_⟩
    · simp at hi
      have hlt := w_ok.1 (i - 1) (by omega)
      have hpos : (0 : ℝ) < (ws.getD (i - 1) (0, 1)).2 := by exact_mod_cast (show 0 < _ by omega)
      exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_lt_one hpos).2 (by exact_mod_cast hlt)⟩
    · unfold xw at he; rw [floor_frac, floor_frac] at he; simp at hi hj
      have := List.inj_on_of_nodup_map (w_ok.2 k (by omega))
        (List.mem_range.2 (show i - 1 < 2 * k + 1 by omega))
        (List.mem_range.2 (show j - 1 < 2 * k + 1 by omega)) (by exact_mod_cast he)
      omega
  · rintro N ⟨⟨k, rfl⟩, x, hx⟩
    by_contra hN
    have ⟨s, hs, _⟩ := bfs_holds (x := x)
      (fun h hh => hx _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ⟨h + 1, by ring⟩)
      (n := 19) (h := 0) (L := [.nil]) (by omega) ⟨.nil, .head _, by simp [Holds]⟩
    rw [bfs_empty] at hs; cases hs

end P

theorem OMA.solution : type_of% @OMA.S_mo_152722.main := P.main_proof
