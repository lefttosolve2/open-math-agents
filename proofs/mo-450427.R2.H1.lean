import OMAReductions.R_mo_450427_R2

/-!
Credit: @bigdegenenergy

The finite check uses a verified depth-first search. It tries prime-sum edges
only, removing each chosen vertex from the list of vertices still to visit.
The parity argument avoids having to exhaust the search tree for endpoints of
the wrong parity.
-/

open OMA.S_mo_450427 (HasPrimeSumPath Admissible)

private def walk (b : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, a, _ => decide (a = b)
  | k + 1, a, r => r.any fun c => decide (Nat.Prime (a + c)) && walk b k c (r.erase c)

private theorem walk_spec (b k a : ℕ) (r : List ℕ) (hk : r.length = k) :
    walk b k a r = true ↔
      ∃ t : List ℕ, t.Perm r ∧ (a :: t).getLast? = some b ∧
        (a :: t).IsChain (fun x y => (x + y).Prime) := by
  induction k generalizing a r with
  | zero =>
    have hr : r = [] := List.length_eq_zero_iff.mp hk
    subst r
    simp [walk]
  | succ k ih =>
    simp only [walk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    have length_of_erase (c : ℕ) (hm : c ∈ r) : (r.erase c).length = k := by
      have he := List.length_erase_add_one hm
      omega
    constructor
    · rintro ⟨c, hm, hp, hs⟩
      obtain ⟨t, ht, hl, hc⟩ := (ih c (r.erase c) (length_of_erase c hm)).mp hs
      exact ⟨c :: t, (ht.cons c).trans (List.perm_cons_erase hm).symm,
        by simpa using hl, List.isChain_cons_cons.mpr ⟨hp, hc⟩⟩
    · rintro ⟨t, ht, hl, hc⟩
      cases t with
      | nil => have h := ht.length_eq; simp at h; omega
      | cons c t =>
        have hm : c ∈ r := ht.mem_iff.mp (by simp)
        have ht' : t.Perm (r.erase c) := (ht.trans (List.perm_cons_erase hm)).cons_inv
        refine ⟨c, hm, (List.isChain_cons_cons.mp hc).1,
          (ih c (r.erase c) (length_of_erase c hm)).mpr
            ⟨t, ht', by simpa using hl, (List.isChain_cons_cons.mp hc).2⟩⟩

private def pathCheck (n a b : ℕ) : Bool :=
  let r := (List.range' 1 n).erase a
  walk b r.length a r

private theorem pathCheck_spec {n a b : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    pathCheck n a b = true ↔ HasPrimeSumPath n a b := by
  have hm : a ∈ List.range' 1 n := List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩
  have hperm := List.perm_cons_erase hm
  unfold pathCheck HasPrimeSumPath
  rw [walk_spec _ _ _ _ rfl]
  constructor
  · rintro ⟨t, ht, hb, hc⟩
    exact ⟨a :: t, (ht.cons a).trans hperm.symm, rfl, hb, hc⟩
  · rintro ⟨l, hl, hh, hb, hc⟩
    cases l with
    | nil => simp at hh
    | cons c t =>
      have he : c = a := by simpa using hh
      subst c
      exact ⟨t, (hl.trans hperm).cons_inv, hb, hc⟩

private def ParityOK (n a b : ℕ) : Prop :=
  (n % 2 = 1 ∧ a % 2 = 1 ∧ b % 2 = 1) ∨
    (n % 2 = 0 ∧ (a % 2 = 1 ↔ b % 2 = 0))

private theorem chain_count (l : List ℕ) {a b : ℕ}
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hn : l.Nodup) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hc : l.IsChain (fun x y => (x + y).Prime)) :
    2 * (l.map (· % 2)).sum + 1 = l.length + a % 2 + b % 2 := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x t ih =>
    have hax : x = a := by simpa using ha
    subst a
    cases t with
    | nil =>
      have hbx : x = b := by simpa using hb
      subst b
      simp
      omega
    | cons y ys =>
      have hd := List.nodup_cons.mp hn
      have hxy : x ≠ y := fun h => hd.1 (by simp [h])
      have hx := hpos x (by simp)
      have hy := hpos y (by simp)
      have hcc := List.isChain_cons_cons.mp hc
      have hpar : (x + y) % 2 = 1 := hcc.1.eq_two_or_odd.resolve_left (by omega)
      have hr := ih (a := y) (b := b) rfl (by simpa using hb) hd.2
        (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hcc.2
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
      omega

private theorem range_count (n : ℕ) :
    2 * ((List.range' 1 n).map (· % 2)).sum = n + n % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range'_concat]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega

private theorem parity_of_path {n a b : ℕ} (h : HasPrimeSumPath n a b) : ParityOK n a b := by
  obtain ⟨l, hp, ha, hb, hc⟩ := h
  have hd : l.Nodup := hp.nodup_iff.mpr (List.nodup_range' (h := by decide))
  have hpos : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (hp.mem_iff.mp hx)
    omega
  have hs := (hp.map (· % 2)).sum_eq
  have hl := hp.length_eq
  rw [List.length_range'] at hl
  have he := chain_count l ha hb hd hpos hc
  rw [hs, hl, range_count] at he
  unfold ParityOK
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem bounded_check (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 12) :
    ∀ i j : Fin (n + 1), 1 ≤ i.val → 1 ≤ j.val → i.val ≠ j.val →
      ((ParityOK n i.val j.val ∧
        ¬ (n = 5 ∧ ({i.val, j.val} : Finset ℕ) = {1, 3}) ∧
        ¬ (n = 6 ∧ ({i.val, j.val} : Finset ℕ) = {1, 2})) ↔
        (ParityOK n i.val j.val ∧ pathCheck n i.val j.val = true)) := by
  unfold ParityOK
  interval_cases n <;> decide +kernel

theorem OMA.solution : OMA.R_mo_450427_R2.H1 := by
  intro n a b hn hn' ha hb hab
  rw [Finset.mem_Icc] at ha hb
  have h := bounded_check n hn hn' ⟨a, by omega⟩ ⟨b, by omega⟩ ha.1 hb.1 hab
  change (ParityOK n a b ∧ ¬ (n = 5 ∧ ({a, b} : Finset ℕ) = {1, 3}) ∧
      ¬ (n = 6 ∧ ({a, b} : Finset ℕ) = {1, 2})) ↔
    (ParityOK n a b ∧ pathCheck n a b = true) at h
  rw [pathCheck_spec ha.1 ha.2] at h
  unfold Admissible
  simp only [Nat.odd_iff, Nat.even_iff]
  exact ⟨fun hp => h.mpr ⟨parity_of_path hp, hp⟩, fun had => (h.mp had).2⟩
