import OMAStatements.S_oeis_a268188
import Mathlib

/-!
# Proof of OEIS A268188

We prove that for every `n ≥ 1`, the sum of the Durfee square sizes over all no-leg partitions
of `n` equals the total number of parts over all partitions of `n` whose parts differ by at
least 2.

First, we characterize no-leg partitions as those in which every part is at least the number of
parts, noting that on such partitions the Durfee square size equals the number of parts.
Second, we construct an explicit part-count-preserving bijection between no-leg partitions of
`n` and partitions of `n` with parts differing by at least 2, acting on the sorted list of parts
by `L[i] ↦ L[i] - d + (2 * i + 1)` with inverse `M[i] ↦ M[i] - (2 * i + 1) + d`.
-/

namespace OMA.A268188Proof

open OMA.S_oeis_a268188

private lemma card_le_sum_of_pos (s : Multiset ℕ) (h : ∀ x ∈ s, 1 ≤ x) : s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs : s.card ≤ s.sum := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma card_le_n {n : ℕ} (p : n.Partition) : p.parts.card ≤ n :=
  le_trans (card_le_sum_of_pos p.parts (fun _ hx => p.parts_pos hx))
    (le_of_eq p.parts_sum)

private lemma durfee_le_card {n : ℕ} (p : n.Partition) : durfee p ≤ p.parts.card := by
  unfold durfee
  apply Finset.sup_le
  intro d hd
  rw [Finset.mem_filter] at hd
  exact le_trans hd.2 (Multiset.card_le_card (Multiset.filter_le _ _))

private lemma le_durfee {n : ℕ} (p : n.Partition) {d : ℕ} (hdn : d ≤ n)
    (hdc : d ≤ (p.parts.filter (fun x => d ≤ x)).card) : d ≤ durfee p := by
  unfold durfee
  have hmem : d ∈ (Finset.range (n + 1)).filter
      (fun k => k ≤ (p.parts.filter (fun x => k ≤ x)).card) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hdn, hdc⟩
  exact Finset.le_sup (f := id) hmem

private lemma noLeg_iff {n : ℕ} (p : n.Partition) :
    NoLeg p ↔ ∀ x ∈ p.parts, p.parts.card ≤ x := by
  constructor
  · intro h
    set S := (Finset.range (n + 1)).filter
      (fun k => k ≤ (p.parts.filter (fun x => k ≤ x)).card)
    have hne : S.Nonempty := by
      refine ⟨0, ?_⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos n, Nat.zero_le _⟩
    obtain ⟨k, hkS, hkEq⟩ := Finset.exists_mem_eq_sup S hne id
    have hkd : k = p.parts.card := by
      have : durfee p = k := hkEq
      rw [← h] at this
      exact this.symm
    rw [Finset.mem_filter] at hkS
    have hcard : p.parts.card ≤ (p.parts.filter (fun x => p.parts.card ≤ x)).card := by
      simpa [hkd] using hkS.2
    have hfeq : p.parts.filter (fun x => p.parts.card ≤ x) = p.parts :=
      Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hcard
    exact Multiset.filter_eq_self.mp hfeq
  · intro h
    have hfeq : p.parts.filter (fun x => p.parts.card ≤ x) = p.parts :=
      Multiset.filter_eq_self.mpr h
    have hle : p.parts.card ≤ durfee p :=
      le_durfee p (card_le_n p) (by rw [hfeq])
    exact le_antisymm hle (durfee_le_card p)

private lemma sum_odd (d : ℕ) : (∑ i : Fin d, (2 * i.val + 1)) = d * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma sort_coe_eq_self {L : List ℕ} (hL : L.Pairwise (· ≤ ·)) :
    (L : Multiset ℕ).sort (· ≤ ·) = L := by
  have hperm : ((L : Multiset ℕ).sort (· ≤ ·)).Perm L := by
    rw [← Multiset.coe_eq_coe]
    exact Multiset.sort_eq (L : Multiset ℕ) (· ≤ ·)
  have hsorted : ((L : Multiset ℕ).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ _
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted hL

private lemma sum_fin_getElem (L : List ℕ) :
    (∑ i : Fin L.length, L[i.val]) = L.sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem

private lemma pairwise_gap_two_of_diffTwo {n : ℕ} {q : n.Partition} (hq : DiffTwo q) :
    (q.parts.sort (· ≤ ·)).Pairwise (fun x y => x + 2 ≤ y) := by
  set M := q.parts.sort (· ≤ ·)
  have hsort : M.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hnodup : M.Nodup := by
    rw [← Multiset.coe_nodup]
    show (q.parts.sort (· ≤ ·) : Multiset ℕ).Nodup
    rw [Multiset.sort_eq]
    exact hq.1
  rw [List.pairwise_iff_getElem] at hsort ⊢
  intro i j hi hj hij
  have hle : M[i] ≤ M[j] := hsort i j hi hj hij
  have hne : M[i] ≠ M[j] := by
    rw [List.nodup_iff_injective_getElem] at hnodup
    intro heq
    have := hnodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this
    omega
  have hlt : M[i] < M[j] := lt_of_le_of_ne hle hne
  have hmi : M[i] ∈ q.parts := by
    rw [← Multiset.mem_sort (· ≤ ·)]
    exact List.getElem_mem hi
  have hmj : M[j] ∈ q.parts := by
    rw [← Multiset.mem_sort (· ≤ ·)]
    exact List.getElem_mem hj
  exact hq.2 M[i] hmi M[j] hmj hlt

private lemma gap_two_linear {M : List ℕ} (hgap : M.Pairwise (fun x y => x + 2 ≤ y))
    {i j : ℕ} (hi : i < M.length) (hj : j < M.length) (hij : i ≤ j) :
    M[i] + 2 * (j - i) ≤ M[j] := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hj' : j < M.length := Nat.lt_of_succ_lt hj
      have h1 := ih hj' (Nat.le_of_lt_succ hlt)
      have h2 : M[j] + 2 ≤ M[j + 1] :=
        (List.pairwise_iff_getElem.mp hgap) j (j + 1) hj' hj (Nat.lt_succ_self j)
      omega

private lemma gap_two_lower_bound {M : List ℕ} (hgap : M.Pairwise (fun x y => x + 2 ≤ y))
    (hpos : ∀ x ∈ M, 1 ≤ x) {i : ℕ} (hi : i < M.length) :
    2 * i + 1 ≤ M[i] := by
  have h0 : 1 ≤ M[0] := hpos M[0] (List.getElem_mem (Nat.pos_of_ne_zero (by omega)))
  have hlin := gap_two_linear hgap (Nat.pos_of_ne_zero (by omega)) hi (Nat.zero_le i)
  omega

private def fwdList {n : ℕ} (p : n.Partition) : List ℕ :=
  let L := p.parts.sort (· ≤ ·)
  List.ofFn (fun i : Fin L.length => L[i.val] - L.length + (2 * i.val + 1))

private lemma fwdList_pairwise_gap {n : ℕ} (p : n.Partition) (hp : NoLeg p) :
    (fwdList p).Pairwise (fun x y => x + 2 ≤ y) := by
  have hge : ∀ x ∈ p.parts.sort (· ≤ ·), (p.parts.sort (· ≤ ·)).length ≤ x := by
    intro x hx
    rw [Multiset.length_sort]
    exact (noLeg_iff p).mp hp x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hsort : (p.parts.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  rw [fwdList, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  have hle := (List.pairwise_iff_getElem.mp hsort) i j hi hj hij
  have hgi := hge _ (List.getElem_mem hi)
  have hgj := hge _ (List.getElem_mem hj)
  omega

private lemma fwdList_sum {n : ℕ} (p : n.Partition) (hp : NoLeg p) :
    (fwdList p).sum = n := by
  set L := p.parts.sort (· ≤ ·)
  have hlen : L.length = p.parts.card := Multiset.length_sort (· ≤ ·)
  have hge : ∀ i : Fin L.length, L.length ≤ L[i.val] := by
    intro i
    have hmem : L[i.val] ∈ p.parts := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
    have hle := (noLeg_iff p).mp hp L[i.val] hmem
    omega
  have hadd : (∑ i : Fin L.length, (L[i.val] - L.length + (2 * i.val + 1))) +
      (∑ _ : Fin L.length, L.length) =
      (∑ i : Fin L.length, L[i.val]) + (∑ i : Fin L.length, (2 * i.val + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have := hge i
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_odd, sum_fin_getElem] at hadd
  have hLsum : L.sum = n := by
    rw [← Multiset.sum_coe]
    change (p.parts.sort (· ≤ ·) : Multiset ℕ).sum = n
    rw [Multiset.sort_eq, p.parts_sum]
  have hfsum : (fwdList p).sum = ∑ i : Fin L.length, (L[i.val] - L.length + (2 * i.val + 1)) := by
    change (List.ofFn (fun i : Fin L.length => L[i.val] - L.length + (2 * i.val + 1))).sum = _
    exact List.sum_ofFn
  omega

private def fwd {n : ℕ} (p : n.Partition) (hp : NoLeg p) : n.Partition where
  parts := (fwdList p : Multiset ℕ)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe, fwdList, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    omega
  parts_sum := by
    rw [Multiset.sum_coe]
    exact fwdList_sum p hp

private lemma fwd_diffTwo {n : ℕ} (p : n.Partition) (hp : NoLeg p) :
    DiffTwo (fwd p hp) := by
  have hgap := fwdList_pairwise_gap p hp
  constructor
  · change ((fwdList p : Multiset ℕ)).Nodup
    rw [Multiset.coe_nodup]
    exact hgap.imp (by intro a b h; omega)
  · intro x hx y hy hxy
    change x ∈ (fwdList p : Multiset ℕ) at hx
    change y ∈ (fwdList p : Multiset ℕ) at hy
    rw [Multiset.mem_coe, List.mem_iff_getElem] at hx hy
    rcases hx with ⟨i, hi, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (List.pairwise_iff_getElem.mp hgap) i j hi hj hij
    · exact absurd hxy (lt_irrefl _)
    · have := (List.pairwise_iff_getElem.mp hgap) j i hj hi hji
      omega

private lemma fwd_card {n : ℕ} (p : n.Partition) (hp : NoLeg p) :
    (fwd p hp).parts.card = p.parts.card := by
  change ((fwdList p : Multiset ℕ)).card = p.parts.card
  rw [Multiset.coe_card, fwdList, List.length_ofFn, Multiset.length_sort]

private def bwdList {n : ℕ} (q : n.Partition) : List ℕ :=
  let M := q.parts.sort (· ≤ ·)
  List.ofFn (fun i : Fin M.length => M[i.val] - (2 * i.val + 1) + M.length)

private lemma bwdList_pairwise_le {n : ℕ} (q : n.Partition) (hq : DiffTwo q) :
    (bwdList q).Pairwise (· ≤ ·) := by
  set M := q.parts.sort (· ≤ ·)
  have hgap : M.Pairwise (fun x y => x + 2 ≤ y) := pairwise_gap_two_of_diffTwo hq
  have hpos : ∀ x ∈ M, 1 ≤ x := by
    intro x hx
    have := q.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    omega
  change (List.ofFn (fun i : Fin M.length => M[i.val] - (2 * i.val + 1) + M.length)).Pairwise (· ≤ ·)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  have hli := gap_two_lower_bound hgap hpos hi
  have hlj := gap_two_lower_bound hgap hpos hj
  have hlin := gap_two_linear hgap hi hj (le_of_lt hij)
  omega

private lemma bwdList_sum {n : ℕ} (q : n.Partition) (hq : DiffTwo q) :
    (bwdList q).sum = n := by
  set M := q.parts.sort (· ≤ ·)
  have hgap : M.Pairwise (fun x y => x + 2 ≤ y) := pairwise_gap_two_of_diffTwo hq
  have hpos : ∀ x ∈ M, 1 ≤ x := by
    intro x hx
    have := q.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    omega
  have hadd : (∑ i : Fin M.length, (M[i.val] - (2 * i.val + 1) + M.length)) +
      (∑ i : Fin M.length, (2 * i.val + 1)) =
      (∑ i : Fin M.length, M[i.val]) + (∑ _ : Fin M.length, M.length) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have := gap_two_lower_bound hgap hpos i.isLt
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_odd, sum_fin_getElem] at hadd
  have hMsum : M.sum = n := by
    rw [← Multiset.sum_coe]
    change (q.parts.sort (· ≤ ·) : Multiset ℕ).sum = n
    rw [Multiset.sort_eq, q.parts_sum]
  have hbsum : (bwdList q).sum = ∑ i : Fin M.length, (M[i.val] - (2 * i.val + 1) + M.length) := by
    change (List.ofFn (fun i : Fin M.length => M[i.val] - (2 * i.val + 1) + M.length)).sum = _
    exact List.sum_ofFn
  omega

private def bwd {n : ℕ} (q : n.Partition) (hq : DiffTwo q) : n.Partition where
  parts := (bwdList q : Multiset ℕ)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe, bwdList, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    have hlen : 0 < (q.parts.sort (· ≤ ·)).length := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    omega
  parts_sum := by
    rw [Multiset.sum_coe]
    exact bwdList_sum q hq

private lemma bwd_noLeg {n : ℕ} (q : n.Partition) (hq : DiffTwo q) :
    NoLeg (bwd q hq) := by
  rw [noLeg_iff]
  intro x hx
  change x ∈ (bwdList q : Multiset ℕ) at hx
  change ((bwdList q : Multiset ℕ)).card ≤ x
  rw [Multiset.coe_card]
  rw [Multiset.mem_coe, bwdList, List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  simp [bwdList]

private lemma bwd_fwd {n : ℕ} (p : n.Partition) (hp : NoLeg p) :
    bwd (fwd p hp) (fwd_diffTwo p hp) = p := by
  apply Nat.Partition.ext
  change (bwdList (fwd p hp) : Multiset ℕ) = p.parts
  have hsorted : (fwdList p).Pairwise (· ≤ ·) :=
    (fwdList_pairwise_gap p hp).imp (by intro a b h; omega)
  have hsort_eq : (fwd p hp).parts.sort (· ≤ ·) = fwdList p :=
    sort_coe_eq_self hsorted
  have hlist : bwdList (fwd p hp) = p.parts.sort (· ≤ ·) := by
    apply List.ext_getElem
    · simp [bwdList, hsort_eq, fwdList]
    · intro i h1 h2
      simp only [bwdList, List.getElem_ofFn]
      have hlen : ((fwd p hp).parts.sort (· ≤ ·)).length = (p.parts.sort (· ≤ ·)).length := by
        rw [hsort_eq, fwdList, List.length_ofFn]
      have hget : ((fwd p hp).parts.sort (· ≤ ·))[i]'(by omega) =
          (p.parts.sort (· ≤ ·))[i]'h2 - (p.parts.sort (· ≤ ·)).length + (2 * i + 1) := by
        simp [hsort_eq, fwdList]
      have hge : (p.parts.sort (· ≤ ·)).length ≤ (p.parts.sort (· ≤ ·))[i]'h2 := by
        rw [Multiset.length_sort]
        exact (noLeg_iff p).mp hp _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))
      rw [hget, hlen]
      omega
  rw [hlist, Multiset.sort_eq]

private lemma fwd_bwd {n : ℕ} (q : n.Partition) (hq : DiffTwo q) :
    fwd (bwd q hq) (bwd_noLeg q hq) = q := by
  apply Nat.Partition.ext
  change (fwdList (bwd q hq) : Multiset ℕ) = q.parts
  have hsort_eq : (bwd q hq).parts.sort (· ≤ ·) = bwdList q :=
    sort_coe_eq_self (bwdList_pairwise_le q hq)
  have hgap := pairwise_gap_two_of_diffTwo hq
  have hpos : ∀ x ∈ q.parts.sort (· ≤ ·), 1 ≤ x := by
    intro x hx
    have := q.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    omega
  have hlist : fwdList (bwd q hq) = q.parts.sort (· ≤ ·) := by
    apply List.ext_getElem
    · simp [fwdList, hsort_eq, bwdList]
    · intro i h1 h2
      simp only [fwdList, List.getElem_ofFn]
      have hlen : ((bwd q hq).parts.sort (· ≤ ·)).length = (q.parts.sort (· ≤ ·)).length := by
        rw [hsort_eq, bwdList, List.length_ofFn]
      have hget : ((bwd q hq).parts.sort (· ≤ ·))[i]'(by omega) =
          (q.parts.sort (· ≤ ·))[i]'h2 - (2 * i + 1) + (q.parts.sort (· ≤ ·)).length := by
        simp [hsort_eq, bwdList]
      have hlb := gap_two_lower_bound hgap hpos h2
      rw [hget, hlen]
      omega
  rw [hlist, Multiset.sort_eq]

theorem main_proof : ∀ n : ℕ, 1 ≤ n → a n =
    ∑ p ∈ Finset.univ.filter (fun p : n.Partition => DiffTwo p), p.parts.card := by
  intro n _hn
  unfold a
  refine Finset.sum_bij (fun p hp => fwd p (Finset.mem_filter.mp hp).2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fwd_diffTwo p (Finset.mem_filter.mp hp).2⟩
  · intro p1 hp1 p2 hp2 heq
    have h1 := bwd_fwd p1 (Finset.mem_filter.mp hp1).2
    have h2 := bwd_fwd p2 (Finset.mem_filter.mp hp2).2
    have h3 : bwd (fwd p1 (Finset.mem_filter.mp hp1).2)
        (fwd_diffTwo p1 (Finset.mem_filter.mp hp1).2) =
        bwd (fwd p2 (Finset.mem_filter.mp hp2).2)
        (fwd_diffTwo p2 (Finset.mem_filter.mp hp2).2) := by
      congr 1
    rw [h1, h2] at h3
    exact h3
  · intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    refine ⟨bwd q hq', ?_, fwd_bwd q hq'⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, bwd_noLeg q hq'⟩
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [← hp', fwd_card p hp']

end OMA.A268188Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268188.main :=
  OMA.A268188Proof.main_proof
