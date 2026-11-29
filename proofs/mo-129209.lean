import OMAStatements.S_mo_129209

/-!
Read the auxiliary peg at each level of the Hanoi recursion. Consecutive
auxiliary pegs differ, and the disk at that level is on the remaining peg.
If each peg receives k disks, the endpoint count identities force the
auxiliary walk to close and to visit each peg k times before its final step.
Closing and restricting are inverse maps between the resulting walks and
the cyclic words.

Source: https://mathoverflow.net/questions/129209
-/

namespace OMA.Hanoi

open OMA.S_mo_129209

abbrev Color := Fin 3

def indicator (x y : Color) : ℕ := if x = y then 1 else 0

/-- The remaining peg when the two auxiliary pegs are different. -/
def third (x y : Color) : Color :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

theorem third_unique : ∀ x y z : Color, x ≠ y → x ≠ z → y ≠ z → third x y = z := by
  decide

theorem exhaustive : ∀ s t a b : Color, s ≠ t → s ≠ a → t ≠ a → b ≠ a → b = s ∨ b = t := by
  decide

theorem indicator_three : ∀ x y z : Color, x ≠ y →
    indicator x z + indicator y z + indicator (third x y) z = 1 := by decide

/-- Walks of successive auxiliary pegs, listed in the order of the Hanoi recursion. -/
def walks : (n : ℕ) → Color → Color → Color → List (Fin (n+1) → Color)
  | 0, _, _, a => [fun _ => a]
  | n+1, s, t, a => (walks n s a t).map (Fin.cons a) ++ (walks n a t s).map (Fin.cons a)

def Valid {n : ℕ} (w : Fin (n+1) → Color) (a : Color) : Prop :=
  w 0 = a ∧ ∀ i : Fin n, w i.castSucc ≠ w i.succ

private theorem cast_zero (n : ℕ) : (0 : Fin (n+1)).castSucc = 0 := rfl

private theorem cons_adj {n : ℕ} {w : Fin (n+1) → Color} {a : Color} :
    Valid (Fin.cons a w) a ↔ a ≠ w 0 ∧ ∀ i : Fin n, w i.castSucc ≠ w i.succ := by
  rw [Valid, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, true_and, cast_zero, Fin.cons_succ, Fin.castSucc_succ]

theorem mem_walks {n : ℕ} {s t a : Color} (hst : s ≠ t) (hsa : s ≠ a) (hta : t ≠ a)
    {w : Fin (n+1) → Color} : w ∈ walks n s t a ↔ Valid w a := by
  induction n generalizing s t a with
  | zero =>
    simp only [walks, List.mem_singleton, Valid]
    constructor
    · intro hw
      subst w
      exact ⟨rfl, Fin.elim0⟩
    · rintro ⟨hh, _⟩
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have := i.isLt
        simp only [Fin.val_zero]
        omega
      simpa [hi] using hh
  | succ n ih =>
    rw [walks, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · have ht := (ih hsa hst hta.symm).1 hv
        exact cons_adj.2 ⟨ht.1 ▸ hta.symm, ht.2⟩
      · have hs := (ih hta.symm hsa.symm hst.symm).1 hv
        exact cons_adj.2 ⟨hs.1 ▸ hsa.symm, hs.2⟩
    · intro hw
      let v : Fin (n+1) → Color := fun i => w i.succ
      have hcons : Fin.cons a v = w := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cons_zero, hw.1]
        · rw [Fin.cons_succ]
      obtain ⟨hneq, hadj⟩ := cons_adj.1 (hcons ▸ hw)
      rcases exhaustive s t a (v 0) hst hsa hta hneq.symm with hs | ht
      · exact Or.inr ⟨v, (ih hta.symm hsa.symm hst.symm).2 ⟨hs, hadj⟩, hcons⟩
      · exact Or.inl ⟨v, (ih hsa hst hta.symm).2 ⟨ht, hadj⟩, hcons⟩

theorem walks_nodup (n : ℕ) {s t a : Color} (hst : s ≠ t) (hsa : s ≠ a) (hta : t ≠ a) :
    (walks n s t a).Nodup := by
  induction n generalizing s t a with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks, List.nodup_append']
    have hinj : Function.Injective (fun w : Fin (n+1) → Color => (Fin.cons a w : Fin (n+2) → Color)) := by
      intro u v h
      funext i
      simpa using congrFun h i.succ
    refine ⟨(ih hsa hst hta.symm).map hinj, (ih hta.symm hsa.symm hst.symm).map hinj, ?_⟩
    intro f hleft hright
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hleft
    obtain ⟨v, hv, he⟩ := List.mem_map.1 hright
    have hut := (mem_walks hsa hst hta.symm).1 hu
    have hvs := (mem_walks hta.symm hsa.symm hst.symm).1 hv
    exact hst (hvs.1.symm.trans ((congrFun (hinj he) 0).trans hut.1))

/-- The number of disks on peg c is the number of steps with remaining peg c. -/
def disks {n : ℕ} (w : Fin (n+1) → Color) (c : Color) : ℕ :=
  ∑ i : Fin n, indicator (third (w i.castSucc) (w i.succ)) c

private theorem disks_cons {n : ℕ} (a c : Color) (w : Fin (n+1) → Color) :
    disks (Fin.cons a w) c = indicator (third a (w 0)) c + disks w c := by
  rw [disks, Fin.sum_univ_succ]
  simp only [cast_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, disks]

def counts {n : ℕ} (s t a : Color) (w : Fin (n+1) → Color) : ℕ × ℕ × ℕ :=
  (disks w s, disks w t, disks w a)

theorem map_counts (n : ℕ) {s t a : Color} (hst : s ≠ t) (hsa : s ≠ a) (hta : t ≠ a) :
    (walks n s t a).map (counts s t a) = hanoiStates n := by
  induction n generalizing s t a with
  | zero => simp [walks, counts, disks, hanoiStates]
  | succ n ih =>
    rw [walks, hanoiStates, List.map_append, List.map_map, List.map_map]
    congr 1
    · rw [← ih hsa hst hta.symm, List.map_map]
      apply List.map_congr_left
      intro w hw
      have hw0 := ((mem_walks hsa hst hta.symm).1 hw).1
      have hthird : third a t = s := third_unique a t s hta.symm hsa.symm hst.symm
      simp [counts, disks_cons, hw0, hthird, indicator, hst, hsa, Nat.add_comm]
    · rw [← ih hta.symm hsa.symm hst.symm, List.map_map]
      apply List.map_congr_left
      intro w hw
      have hw0 := ((mem_walks hta.symm hsa.symm hst.symm).1 hw).1
      have hthird : third a s = t := third_unique a s t hsa.symm hta.symm hst
      simp [counts, disks_cons, hw0, hthird, indicator, hst.symm, hta, Nat.add_comm]

end OMA.Hanoi

open OMA.S_mo_129209

namespace OMA.Hanoi

private def starts {n : ℕ} (w : Fin (n+1) → Color) (c : Color) : ℕ :=
  ∑ i : Fin n, indicator (w i.castSucc) c

private def ends {n : ℕ} (w : Fin (n+1) → Color) (c : Color) : ℕ :=
  ∑ i : Fin n, indicator (w i.succ) c

private theorem endpoint_count {n : ℕ} (w : Fin (n+1) → Color) (c : Color) :
    starts w c + indicator (w (Fin.last n)) c = ends w c + indicator (w 0) c := by
  have h₁ := Fin.sum_univ_castSucc (fun i : Fin (n+1) => indicator (w i) c)
  have h₂ := Fin.sum_univ_succ (fun i : Fin (n+1) => indicator (w i) c)
  unfold starts ends
  omega

private theorem all_colors {n : ℕ} {w : Fin (n+1) → Color} {a : Color}
    (hw : Valid w a) (c : Color) : starts w c + ends w c + disks w c = n := by
  unfold starts ends disks
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, (1 : ℕ) :=
      Finset.sum_congr rfl fun i _ => indicator_three _ _ _ (hw.2 i)
    _ = n := by simp

private theorem balanced_iff {n k : ℕ} (hsize : n = 3*k)
    {w : Fin (n+1) → Color} {a : Color} (hw : Valid w a) :
    (∀ c, disks w c = k) ↔ w (Fin.last n) = w 0 ∧ ∀ c, starts w c = k := by
  constructor
  · intro hd
    have hc : w (Fin.last n) = w 0 := by
      by_contra hn
      have hleft := endpoint_count w (w 0)
      have hsum := all_colors hw (w 0)
      rw [hd] at hsum
      have hlast : indicator (w (Fin.last n)) (w 0) = 0 := by simp [indicator, hn]
      have hfirst : indicator (w 0) (w 0) = 1 := by simp [indicator]
      rw [hlast, hfirst] at hleft
      omega
    refine ⟨hc, ?_⟩
    intro c
    have hleft := endpoint_count w c
    have hsum := all_colors hw c
    rw [hc] at hleft
    rw [hd] at hsum
    omega
  · rintro ⟨hc, hs⟩ c
    have hleft := endpoint_count w c
    have hsum := all_colors hw c
    rw [hc, hs] at hleft
    rw [hs] at hsum
    omega

private def words (n k : ℕ) [NeZero n] : Finset (Fin n → Color) :=
  Finset.univ.filter fun w : Fin n → Color =>
    w 0 = 0 ∧ (∀ c : Color, (Finset.univ.filter fun i => w i = c).card = k) ∧
      ∀ i, w i ≠ w (i+1)

private def balancedWalks (n k : ℕ) : Finset (Fin (n+1) → Color) :=
  (walks n 1 2 0).toFinset.filter (fun w => ∀ c, disks w c = k)

private theorem mem_balanced {n k : ℕ} {w : Fin (n+1) → Color} :
    w ∈ balancedWalks n k ↔ Valid w 0 ∧ ∀ c, disks w c = k := by
  simp only [balancedWalks, Finset.mem_filter, List.mem_toFinset,
    mem_walks (s := 1) (t := 2) (a := 0) (by decide) (by decide) (by decide)]

private theorem wrap_index {n : ℕ} [NeZero n] (hn : 1 < n)
    {w : Fin (n+1) → Color} (hclose : w (Fin.last n) = w 0) (i : Fin n) :
    w i.succ = w (i+1).castSucc := by
  have hv : (i+1 : Fin n).val = (i.val+1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]
  by_cases hi : i.val+1 < n
  · congr 1
    apply Fin.ext
    rw [Fin.val_succ, Fin.val_castSucc, hv, Nat.mod_eq_of_lt hi]
  · have hi' : i.val+1 = n := by have := i.isLt; omega
    have he : i.succ = Fin.last n := Fin.ext hi'
    have hz : i+1 = (0 : Fin n) := Fin.ext (by simp [hv, hi'])
    rw [he, hz, hclose, Fin.castSucc_zero']

private theorem starts_eq_card {n : ℕ} (w : Fin (n+1) → Color) (c : Color) :
    starts w c = (Finset.univ.filter (fun i : Fin n => w i.castSucc = c)).card := by
  simp [starts, indicator]

private theorem card_walks_words {n k : ℕ} [NeZero n] (hn : 1 < n) (hsize : n=3*k) :
    (balancedWalks n k).card = (words n k).card := by
  refine Finset.card_bij (fun w _ i => w i.castSucc) ?_ ?_ ?_
  · intro w hm
    have hw := mem_balanced.1 hm
    obtain ⟨hc, hs⟩ := (balanced_iff hsize hw.1).1 hw.2
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simpa [Fin.castSucc_zero'] using hw.1.1, ?_, ?_⟩
    · intro c
      rw [← starts_eq_card]
      exact hs c
    · intro i
      rw [← wrap_index hn hc i]
      exact hw.1.2 i
  · intro u hu v hv he
    have hU := mem_balanced.1 hu
    have hV := mem_balanced.1 hv
    have hcU := ((balanced_iff hsize hU.1).1 hU.2).1
    have hcV := ((balanced_iff hsize hV.1).1 hV.2).1
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun he j) i
    simp [hcU, hcV, hU.1.1, hV.1.1]
  · intro z hz
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    let w : Fin (n+1) → Color := Fin.snoc z (z 0)
    have hclose : w (Fin.last n) = w 0 := by simp [w]
    have hvalid : Valid w 0 := by
      refine ⟨by simpa [w] using hz.1, ?_⟩
      intro i
      rw [wrap_index hn hclose i]
      simpa [w] using hz.2.2 i
    have hs : ∀ c, starts w c = k := by
      intro c
      simpa [starts_eq_card, w] using hz.2.1 c
    exact ⟨w, mem_balanced.2 ⟨hvalid, (balanced_iff hsize hvalid).2 ⟨hclose, hs⟩⟩,
      funext (fun i => Fin.snoc_castSucc _ _ _)⟩

private theorem count_filter {α β : Type*} [DecidableEq α] [BEq β] [LawfulBEq β]
    (l : List α) (g : α → β) (v : β) (hl : l.Nodup) :
    (l.map g).count v = (l.toFinset.filter (fun a => (g a == v) = true)).card := by
  change (l.map g).countP (fun x => x == v) = _
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]
  congr 1

private theorem dp_eq_walks (n k : ℕ) : dp k k k n = (balancedWalks n k).card := by
  have hst : (1 : Color) ≠ 2 := by decide
  have hsa : (1 : Color) ≠ 0 := by decide
  have hta : (2 : Color) ≠ 0 := by decide
  unfold dp
  rw [← map_counts n hst hsa hta, count_filter _ _ _ (walks_nodup n hst hsa hta)]
  unfold balancedWalks
  congr 1
  ext w
  simp only [Finset.mem_filter, beq_iff_eq, counts, Prod.mk.injEq, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨h1,h2,h0⟩ c
    fin_cases c <;> assumption
  · intro h
    exact ⟨h 1,h 2,h 0⟩

end OMA.Hanoi

theorem OMA.solution : type_of% @OMA.S_mo_129209.main := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  open OMA.Hanoi in
  calc
    dp (j+1) (j+1) (j+1) (3*(j+1)) = (balancedWalks (3*j+3) (j+1)).card := by
      rw [show 3*(j+1) = 3*j+3 by omega, dp_eq_walks]
    _ = (words (3*j+3) (j+1)).card := card_walks_words (by omega) (by omega)
    _ = balls (j+1-1) := by rw [Nat.add_sub_cancel]; rfl
