import OMAStatements.S_oeis_a288530
import Mathlib


namespace OMA.Aux288530

open OMA.S_oeis_a288530

lemma tri_succ (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h]
  omega

lemma pos_inv (s : ℕ) :
    (pos s).2 ≤ (pos s).1 ∧ s = (pos s).1 * ((pos s).1 + 1) / 2 + ((pos s).1 - (pos s).2) := by
  induction s with
  | zero => simp [pos]
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs : pos (s + 1) = if 0 < (pos s).2 then ((pos s).1, (pos s).2 - 1)
        else ((pos s).1 + 1, (pos s).1 + 1) := rfl
    rw [hs]
    split_ifs with h
    · refine ⟨by simp only; omega, ?_⟩
      simp only
      omega
    · have := tri_succ (pos s).1
      refine ⟨le_refl _, ?_⟩
      simp only
      omega

def idx (n k : ℕ) : ℕ := n * (n + 1) / 2 + (n - k)

lemma tri_lt {m n : ℕ} (h : m < n) : m * (m + 1) / 2 + m < n * (n + 1) / 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tri_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have := ih h'
      omega
    · subst h'
      omega

lemma idx_lt_iff {n k n' k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n') :
    idx n' k' < idx n k ↔ (n' < n ∨ (n' = n ∧ k < k')) := by
  unfold idx
  rcases lt_trichotomy n' n with h | h | h
  · have := tri_lt h
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · subst h
    constructor
    · intro h2; right; omega
    · rintro (h2 | ⟨_, h2⟩)
      · omega
      · omega
  · have := tri_lt h
    constructor
    · intro h2; omega
    · rintro (h2 | ⟨h2, _⟩) <;> omega

lemma idx_inj {n k n' k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n') (h : idx n' k' = idx n k) :
    n' = n ∧ k' = k := by
  have h1 := (idx_lt_iff hk hk').not.mp (by omega)
  have h2 := (idx_lt_iff hk' hk).not.mp (by omega)
  omega

lemma pos_idx {n k : ℕ} (hk : k ≤ n) : pos (idx n k) = (n, k) := by
  obtain ⟨h1, h2⟩ := pos_inv (idx n k)
  have := idx_inj hk h1 h2.symm
  exact Prod.ext this.1 this.2

lemma idx_pos (s : ℕ) : idx (pos s).1 (pos s).2 = s := (pos_inv s).2.symm

lemma mem_terms (t : ℕ) (x : (ℕ × ℕ) × ℕ) : x ∈ terms t ↔ ∃ s < t, x = (pos s, a s) := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    have ht : terms (t + 1) = (pos t, next (terms t) (pos t)) :: terms t := rfl
    rw [ht, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨s, hs, h⟩)
      · exact ⟨t, Nat.lt_succ_self t, h⟩
      · exact ⟨s, Nat.lt_succ_of_lt hs, h⟩
    · rintro ⟨s, hs, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | hs'
      · exact Or.inr ⟨s, hs', h⟩
      · subst hs'
        exact Or.inl h

lemma mem_forb (t w : ℕ) :
    w ∈ (((terms t).filter fun e => onLine e.1 (pos t)).map Prod.snd).toFinset ↔
      ∃ s < t, onLine (pos s) (pos t) ∧ a s = w := by
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, mem_terms, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨⟨s, hs, rfl⟩, hl⟩, rfl⟩
    exact ⟨s, hs, hl, rfl⟩
  · rintro ⟨s, hs, hl, rfl⟩
    exact ⟨(pos s, a s), ⟨⟨s, hs, rfl⟩, hl⟩, rfl⟩

lemma a_eq (t : ℕ) :
    a t = mex (((terms t).filter fun e => onLine e.1 (pos t)).map Prod.snd).toFinset := rfl

lemma mex_not_mem (s : Finset ℕ) : mex s ∉ s :=
  Nat.find_spec (Infinite.exists_notMem_finset s)

lemma mem_of_lt_mex (s : Finset ℕ) {w : ℕ} (h : w < mex s) : w ∈ s := by
  by_contra hw
  exact Nat.find_min (Infinite.exists_notMem_finset s) h hw

lemma M1 {s t : ℕ} (hst : s < t) (hl : onLine (pos s) (pos t)) : a s ≠ a t := by
  intro h
  apply mex_not_mem (((terms t).filter fun e => onLine e.1 (pos t)).map Prod.snd).toFinset
  rw [← a_eq, mem_forb]
  exact ⟨s, hst, hl, h⟩

lemma M2 {t w : ℕ} (hw : w < a t) : ∃ s < t, onLine (pos s) (pos t) ∧ a s = w := by
  rw [a_eq] at hw
  exact (mem_forb t w).mp (mem_of_lt_mex _ hw)

def D (d j : ℕ) : ℕ := T (d + j) j

lemma N1 {d j d' j' : ℕ} (hE : d' + j' < d + j ∨ (d' + j' = d + j ∧ j < j'))
    (hL : d' + j' = d + j ∨ j' = j ∨ d' = d ∨ d' + 2 * j' = d + 2 * j) : D d' j' ≠ D d j := by
  have hs : idx (d' + j') j' < idx (d + j) j := (idx_lt_iff (by omega) (by omega)).mpr (by omega)
  have hl : onLine (pos (idx (d' + j') j')) (pos (idx (d + j) j)) := by
    rw [pos_idx (by omega), pos_idx (by omega)]
    unfold onLine
    simp only
    omega
  exact M1 hs hl

lemma N2 {d j w : ℕ} (hw : w < D d j) : ∃ d' j', (d' + j' < d + j ∨ (d' + j' = d + j ∧ j < j')) ∧
    (d' + j' = d + j ∨ j' = j ∨ d' = d ∨ d' + 2 * j' = d + 2 * j) ∧ D d' j' = w := by
  obtain ⟨s, hs, hl, hv⟩ := M2 (t := idx (d + j) j) hw
  obtain ⟨h1, h2⟩ := pos_inv s
  obtain ⟨⟨n', k'⟩, hp⟩ : ∃ c, pos s = c := ⟨_, rfl⟩
  rw [hp] at h1 h2 hl
  simp only at h1 h2
  rw [pos_idx (by omega)] at hl
  refine ⟨n' - k', k', ?_, ?_, ?_⟩
  · have h3 : idx n' k' < idx (d + j) j := by
      have : idx n' k' = s := h2.symm
      omega
    have := (idx_lt_iff (by omega) h1).mp h3
    omega
  · unfold onLine at hl
    simp only at hl
    omega
  · have hn : n' - k' + k' = n' := by omega
    have : D (n' - k') k' = a s := by
      unfold D
      rw [hn]
      show a (idx n' k') = a s
      rw [show idx n' k' = s from h2.symm]
    rw [this, hv]

lemma col_inj {d d' j : ℕ} (h : D d j = D d' j) : d = d' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact N1 (d := d') (j := j) (d' := d) (j' := j) (by omega) (by omega) h
  · exact N1 (d := d) (j := j) (d' := d') (j' := j) (by omega) (by omega) h.symm

lemma diag_inj {d j j' : ℕ} (h : D d j = D d j') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact N1 (d := d) (j := j') (d' := d) (j' := j) (by omega) (by omega) h
  · exact N1 (d := d) (j := j) (d' := d) (j' := j') (by omega) (by omega) h.symm

lemma L2 : ∀ u d : ℕ, ∃ j ≤ d + u, D d j = u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ihu =>
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  by_contra hcon
  have hcon' : ∀ j, j ≤ d + u → D d j ≠ u := fun j hj h => hcon ⟨j, hj, h⟩
  have hge : u < D d (d + u) := by
    rcases lt_trichotomy (D d (d + u)) u with h | h | h
    · exfalso
      obtain ⟨j', hj', hj'v⟩ := ihu (D d (d + u)) h d
      have := diag_inj hj'v
      omega
    · exact absurd h (hcon' _ le_rfl)
    · exact h
  obtain ⟨d', j', hE, hL, hv⟩ := N2 hge
  rcases hL with hL | hL | hL | hL
  · have hd : d' < d := by omega
    obtain ⟨j'', hj'', hv''⟩ := ihd d' hd
    have := diag_inj (hv''.trans hv.symm)
    omega
  · subst hL
    have hd : d' < d := by omega
    obtain ⟨j'', hj'', hv''⟩ := ihd d' hd
    have := diag_inj (hv''.trans hv.symm)
    omega
  · subst hL
    exact hcon' j' (by omega) hv
  · have hd : d' < d := by omega
    obtain ⟨j'', hj'', hv''⟩ := ihd d' hd
    have := diag_inj (hv''.trans hv.symm)
    omega

lemma L3 {e i u : ℕ} (h : D e i = u) : i ≤ e + u := by
  obtain ⟨j, hj, hv⟩ := L2 u e
  have := diag_inj (hv.trans h.symm)
  omega

lemma L4 (j : ℕ) : D 0 j = j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  obtain ⟨j', hj', hv⟩ := L2 j 0
  rcases Nat.lt_or_ge j' j with h | h
  · have := ih j' h
    omega
  · have : j' = j := by omega
    rw [this] at hv
    exact hv

lemma col_surj (k v : ℕ) : ∃ d, D d k = v := by
  by_contra hcon
  have hcon' : ∀ d, D d k ≠ v := fun d h => hcon ⟨d, h⟩
  have hex : ∀ e, ∃ j, D e j = v := fun e => by
    obtain ⟨j, -, h⟩ := L2 v e
    exact ⟨j, h⟩
  classical
  let p : ℕ → ℕ := fun e => Nat.find (hex e)
  have hp : ∀ e, D e (p e) = v := fun e => Nat.find_spec (hex e)
  have hp_le : ∀ e, p e ≤ e + v := fun e => L3 (hp e)
  have hp_uniq : ∀ e i, D e i = v → i = p e := fun e i h => diag_inj (h.trans (hp e).symm)
  have hp_inj : ∀ e e', p e = p e' → e = e' := by
    intro e e' h
    apply col_inj (j := p e)
    rw [hp e]
    rw [h, hp e']
  let M := 11 * v + 13 * k + 7
  let S1 := (Finset.range (M + 1)).filter (fun d => D d k < v)
  let S2 := (Finset.range (M + 1)).filter (fun d => p d < k)
  let A3 := (Finset.range (M + k + 1)).filter (fun e => e + p e ≤ M + k)
  let A4 := (Finset.range (M + 2 * k + 1)).filter (fun e => e + 2 * p e ≤ M + 2 * k)
  let S3 := A3.image (fun e => e + p e - k)
  let S4 := A4.image (fun e => e + 2 * p e - 2 * k)
  have hcover : Finset.range (M + 1) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro d hd
    rw [Finset.mem_range] at hd
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image, S1, S2,
      S3, S4, A3, A4]
    rcases lt_trichotomy (D d k) v with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hd, h⟩))
    · exact absurd h (hcon' d)
    · obtain ⟨d', j', hE, hL, hv⟩ := N2 h
      have hj := hp_uniq d' j' hv
      rcases hL with hL | hL | hL | hL
      · refine Or.inl (Or.inr ⟨d', ⟨by omega, by omega⟩, by omega⟩)
      · subst hL
        exact absurd hv (hcon' d')
      · subst hL
        exact Or.inl (Or.inl (Or.inr ⟨hd, by omega⟩))
      · exact Or.inr ⟨d', ⟨by omega, by omega⟩, by omega⟩
  have c1 : S1.card ≤ v := by
    have : S1.card ≤ (Finset.range v).card := by
      apply Finset.card_le_card_of_injOn (fun d => D d k)
      · intro d hd
        simp only [S1, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        exact hd.2
      · intro x _ y _ hxy
        exact col_inj hxy
    simpa using this
  have c2 : S2.card ≤ k := by
    have : S2.card ≤ (Finset.range k).card := by
      apply Finset.card_le_card_of_injOn p
      · intro d hd
        simp only [S2, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        exact hd.2
      · intro x _ y _ hxy
        exact hp_inj x y hxy
    simpa using this
  have c3 : S3.card ≤ (M + k + v) / 2 + 1 := by
    refine le_trans Finset.card_image_le ?_
    have : A3.card ≤ (Finset.range ((M + k + v) / 2 + 1)).card := by
      apply Finset.card_le_card_of_injOn p
      · intro e he
        simp only [A3, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at he
        simp only [Finset.coe_range, Set.mem_Iio]
        have := hp_le e
        omega
      · intro x _ y _ hxy
        exact hp_inj x y hxy
    simpa using this
  have c4 : S4.card ≤ (M + 2 * k + v) / 3 + 1 := by
    refine le_trans Finset.card_image_le ?_
    have : A4.card ≤ (Finset.range ((M + 2 * k + v) / 3 + 1)).card := by
      apply Finset.card_le_card_of_injOn p
      · intro e he
        simp only [A4, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at he
        simp only [Finset.coe_range, Set.mem_Iio]
        have := hp_le e
        omega
      · intro x _ y _ hxy
        exact hp_inj x y hxy
    simpa using this
  have hcard := Finset.card_le_card hcover
  have u1 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
  have u2 := Finset.card_union_le (S1 ∪ S2) S3
  have u3 := Finset.card_union_le S1 S2
  rw [Finset.card_range] at hcard
  omega

end OMA.Aux288530

theorem OMA.solution : type_of% @OMA.S_oeis_a288530.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    constructor
    · intro j j' h
      have h' : OMA.Aux288530.D j k = OMA.Aux288530.D j' k := by
        unfold OMA.Aux288530.D
        rw [add_comm j k, add_comm j' k]
        exact h
      exact OMA.Aux288530.col_inj h'
    · intro v
      obtain ⟨d, hd⟩ := OMA.Aux288530.col_surj k v
      refine ⟨d, ?_⟩
      unfold OMA.Aux288530.D at hd
      rw [add_comm] at hd
      exact hd
  · intro n
    have := OMA.Aux288530.L4 n
    unfold OMA.Aux288530.D at this
    rw [zero_add] at this
    exact this
  · intro d
    refine ⟨fun j => OMA.Aux288530.D d j, ⟨?_, ?_⟩, ?_⟩
    · intro j j' h
      exact OMA.Aux288530.diag_inj h
    · intro u
      obtain ⟨j, -, hj⟩ := OMA.Aux288530.L2 u d
      exact ⟨j, hj⟩
    · intro j
      have := OMA.Aux288530.L4 (OMA.Aux288530.D d j)
      unfold OMA.Aux288530.D at this
      rw [zero_add] at this
      show OMA.S_oeis_a288530.T (d + j) j =
        OMA.S_oeis_a288530.T (OMA.S_oeis_a288530.T (d + j) j) (OMA.S_oeis_a288530.T (d + j) j)
      exact this.symm
