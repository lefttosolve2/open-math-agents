import OMAStatements.S_oeis_a160348

open OMA.S_oeis_a160348

private theorem firstUnusedNotMem (used : List ℕ) : firstUnused used ∉ used := by
  apply Nat.sInf_mem (s := {n | n ∉ used})
  refine ⟨used.sum + 1, ?_⟩
  intro h
  have := List.le_sum_of_mem h
  omega

private theorem pathFacts (h : Collatz) (used : List ℕ) (hzero : 0 ∈ used) :
    firstUnused used ∈ newPath used ∧
      (newPath used).Nodup ∧ used.Disjoint (newPath used) := by
  let n := firstUnused used
  let K := hitTime used n
  have hK : (parent^[K]) n ∈ used := by
    apply Nat.sInf_mem (s := {k | (parent^[k]) n ∈ used})
    obtain ⟨k, hk⟩ := h n
    refine ⟨k, ?_⟩
    change (parent^[k]) n ∈ used
    rwa [hk]
  have before (i : ℕ) (hi : i < K) : (parent^[i]) n ∉ used :=
    Nat.notMem_of_lt_sInf (s := {k | (parent^[k]) n ∈ used}) hi
  have hpos : 0 < K := by
    by_contra! hbad
    have hz : K = 0 := by omega
    rw [hz, Function.iterate_zero_apply] at hK
    exact firstUnusedNotMem used hK
  have noRepeat (i j : ℕ) (hi : i < K) (hj : j < K)
      (he : (parent^[i]) n = (parent^[j]) n) : i = j := by
    have noLess (r s : ℕ) (hs : s < K) (hrs : r < s)
        (heq : (parent^[r]) n = (parent^[s]) n) : False := by
      have hEq := congrArg (parent^[K-s]) heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show K - s + s = K by omega] at hEq
      exact before _ (by omega) (hEq.symm ▸ hK)
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (noLess i j hj hij he).elim
    · exact hij
    · exact (noLess j i hi hji he.symm).elim
  change n ∈ ((List.range K).map fun k => (parent^[k]) n).reverse ∧
    ((List.range K).map fun k => (parent^[k]) n).reverse.Nodup ∧
    used.Disjoint ((List.range K).map fun k => (parent^[k]) n).reverse
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_reverse, List.mem_map, List.mem_range]
    exact ⟨0, hpos, rfl⟩
  · rw [List.nodup_reverse]
    apply List.nodup_range.map_on
    intro i hi j hj he
    exact noRepeat i j (List.mem_range.mp hi) (List.mem_range.mp hj) he
  · rw [List.disjoint_left]
    intro x hx hp
    rw [List.mem_reverse, List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact before i (List.mem_range.mp hi) hx

private theorem zeroMem : ∀ k, 0 ∈ labeled k
  | 0 => by simp [labeled]
  | k + 1 => by exact List.mem_append_left _ (zeroMem k)

private theorem coverage (h : Collatz) : ∀ k n : ℕ, n ≤ k → n ∈ labeled k := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst n
    exact zeroMem 0
  | succ k ih =>
    intro n hn
    by_cases hm : n ∈ labeled k
    · exact List.mem_append_left _ hm
    have hnew : n = k + 1 := by
      by_contra! he
      exact hm (ih n (by omega))
    have hfirst : firstUnused (labeled k) = n := by
      apply le_antisymm (Nat.sInf_le (s := {u | u ∉ labeled k}) hm)
      by_contra! hlt
      change firstUnused (labeled k) < n at hlt
      have hmem : firstUnused (labeled k) ∈ labeled k := ih _ (by omega)
      exact firstUnusedNotMem _ hmem
    exact List.mem_append_right _ (hfirst ▸ (pathFacts h (labeled k) (zeroMem k)).1)

private theorem nodup (h : Collatz) : ∀ k, (labeled k).Nodup
  | 0 => by simp [labeled]
  | k + 1 => by
    obtain ⟨_, hp, hd⟩ := pathFacts h (labeled k) (zeroMem k)
    exact (nodup h k).append hp hd

private theorem lengthLower (h : Collatz) : ∀ k, k < (labeled k).length
  | 0 => by simp [labeled]
  | k + 1 => by
    have hm := (pathFacts h (labeled k) (zeroMem k)).1
    have hp := List.length_pos_of_mem hm
    have hi := lengthLower h k
    rw [labeled, List.length_append]
    omega

private theorem labeledPrefix {j k : ℕ} (h : j ≤ k) : ∃ t, labeled k = labeled j ++ t := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step m _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ newPath (labeled m), ?_⟩
    rw [labeled, ← List.append_assoc, ← ht]

private theorem sameIndex {j k n : ℕ} (hs : n ∈ labeled j) (h : j ≤ k) :
    (labeled j).idxOf n = (labeled k).idxOf n := by
  obtain ⟨t, ht⟩ := labeledPrefix h
  rw [ht, List.idxOf_append_of_mem hs]

theorem OMA.solution : type_of% @OMA.S_oeis_a160348.main := by
  intro h
  constructor
  · intro x y he
    let z := max x y
    have hx : x ≤ z := le_max_left _ _
    have hy : y ≤ z := le_max_right _ _
    have hidx :
        (labeled z).idxOf x = (labeled z).idxOf y :=
      (sameIndex (coverage h x x le_rfl) hx).symm.trans
        (he.trans (sameIndex (coverage h y y le_rfl) hy))
    exact (List.idxOf_inj (coverage h z x hx)).mp hidx
  · intro k
    let n := (labeled k)[k]'(lengthLower h k)
    have hmem : n ∈ labeled k := List.getElem_mem _
    have hs := (nodup h k).idxOf_getElem k (lengthLower h k)
    let z := max n k
    refine ⟨n, ?_⟩
    change (labeled n).idxOf n = k
    calc
      _ = (labeled z).idxOf n := sameIndex (coverage h n n le_rfl) (le_max_left _ _)
      _ = (labeled k).idxOf n := (sameIndex hmem (le_max_right _ _)).symm
      _ = k := hs
