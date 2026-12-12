import OMAReductions.R_Erdos128_erdos_128_R2_H3_R3

/-
# Simultaneous exchanges across a minimum half

Partition the vertices inside S by their neighborhood in a test set L
outside it. If r vertices in a single class have the same r neighbors
in L, the two blocks are independent and joined completely. Replacing
the first by the second deletes all r² crossing edges from consideration.
-/
namespace OutsideDegrees
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R3
open scoped Classical
variable {V : Type}

lemma block_exchange (G : SimpleGraph V) (htf : G.CliqueFree 3) (S : Finset V)
    (hopt : ∀ T : Finset V, #T = #S →
      (G.induce (S : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (X Y : Finset V) (hx : X ⊆ S) (hy : Disjoint Y S) (heq : #X = #Y)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    (∑ x ∈ X, #(S.filter (G.Adj x))) + #X * #Y ≤ ∑ y ∈ Y, #(S.filter (G.Adj y)) := by
  by_cases hp : 0 < #X
  · obtain ⟨a,ha⟩ := card_pos.mp hp
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #Y by omega)
    have hi : ∀ x ∈ X, ∀ z ∈ X, ¬G.Adj x z := fun x h z hz he =>
      not_adj_of_cliqueFree_three htf he (hxy z hz b hb) (hxy x h b hb)
    have hj : ∀ y ∈ Y, ∀ z ∈ Y, ¬G.Adj y z := fun y h z hz he =>
      not_adj_of_cliqueFree_three htf (hxy a ha y h) he (hxy a ha z hz)
    let T := Y ∪ (S \ X)
    have hd := hy.mono_right (sdiff_subset (s := S) (t := X))
    have ht : #T = #S := by
      dsimp [T]
      rw [card_union_of_disjoint hd,card_sdiff_of_subset hx]
      have := card_le_card hx
      omega
    have left := induce_edgeSet_ncard_sdiff_indep G hx hi
    have right := induce_edgeSet_ncard_sdiff_indep G (show Y ⊆ T from subset_union_left) hj
    have hr : T \ Y = S \ X := by
      ext z
      simp only [T, mem_sdiff, mem_union]
      have hz : z ∈ Y → z ∉ S := fun e => disjoint_left.mp hy e
      tauto
    rw [hr] at right
    have hh (y : V) (h : y ∈ Y) : #(T.filter (G.Adj y)) + #X = #(S.filter (G.Adj y)) := by
      have he : T.filter (G.Adj y) = (S.filter (G.Adj y)) \ X := by
        ext z
        simp only [T,mem_filter,mem_sdiff,mem_union]
        have := hj y h z
        tauto
      have sub : X ⊆ S.filter (G.Adj y) :=
        fun x h' => mem_filter.mpr ⟨hx h', (hxy x h' y h).symm⟩
      rw [he,card_sdiff_add_card_eq_card sub]
    have hsum := sum_congr (s₁ := Y) rfl hh
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm #Y #X] at hsum
    have := hopt T ht
    omega
  · have hz : X = ∅ := card_eq_zero.mp (by omega)
    simp [hz]

lemma pattern_bound (G : SimpleGraph V) (htf : G.CliqueFree 3) (S : Finset V)
    (hopt : ∀ T : Finset V, #T = #S →
      (G.induce (S : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (L : Finset V) (hne : L.Nonempty) (hd : Disjoint L S) (q : ℕ)
    (hl : ∀ y ∈ L, #(S.filter (G.Adj y)) ≤ q) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) + (∑ y ∈ L, #(S.filter (G.Adj y))) ≤
      #S*q + 2^#L * (#L * #L) := by
  let f (x : V) := L.filter (G.Adj x)
  let bad := S.filter (fun x => q < #(S.filter (G.Adj x)) + #(f x))
  have single (x : V) (hx : x ∈ S) : #(S.filter (G.Adj x)) ≤ q := by
    obtain ⟨y,hy⟩ := hne
    exact (swap_degree hopt x hx y (disjoint_left.mp hd hy)).trans
      ((card_le_card (filter_subset_filter (G.Adj y) (erase_subset x S))).trans (hl y hy))
  have per (Y : Finset V) (hy : Y ∈ L.powerset) :
      #(bad.filter (fun x => f x = Y)) ≤ #L := by
    have sub := mem_powerset.mp hy
    by_contra! h
    have pos : 0 < #Y := by
      obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt h)
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hz,hh⟩ := mem_filter.mp hz
      have := single z hz
      rw [he] at hh
      omega
    obtain ⟨X,hx,hc⟩ := exists_subset_card_eq ((card_le_card sub).trans h.le)
    have hf (x : V) (e : x ∈ X) : f x = Y := (mem_filter.mp (hx e)).2
    have hs (x : V) (e : x ∈ X) : x ∈ bad := (mem_filter.mp (hx e)).1
    have adj (x : V) (e : x ∈ X) (y : V) (ey : y ∈ Y) : G.Adj x y :=
      (mem_filter.mp (show y ∈ L.filter (G.Adj x) from show y ∈ f x by rw [hf x e]; exact ey)).2
    have ex := block_exchange G htf S hopt X Y (fun x e => (mem_filter.mp (hs x e)).1)
      (hd.mono_left sub) hc adj
    have lo : (∑ _x ∈ X, q) < ∑ x ∈ X, (#(S.filter (G.Adj x)) + #Y) := by
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
      intro x e
      have hh := (mem_filter.mp (hs x e)).2
      rwa [hf x e] at hh
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hc] at lo
    have up := sum_le_card_nsmul Y (fun y => #(S.filter (G.Adj y))) q
      (fun y e => hl y (sub e))
    rw [smul_eq_mul] at up
    rw [hc] at ex
    omega
  have hsize : #bad ≤ 2^#L * #L := by
    have hcov : bad ⊆ L.powerset.biUnion (fun Y => bad.filter (fun x => f x = Y)) :=
      fun x hx => mem_biUnion.mpr ⟨f x,mem_powerset.mpr (filter_subset _ _),
        mem_filter.mpr ⟨hx,rfl⟩⟩
    apply (card_le_card hcov).trans
    apply card_biUnion_le.trans
    simpa only [smul_eq_mul,card_powerset] using
      sum_le_card_nsmul L.powerset (fun Y => #(bad.filter (fun x => f x = Y))) #L per
  have flip : ∑ y ∈ L, #(S.filter (G.Adj y)) = ∑ x ∈ S, #(f x) := by
    simp_rw [f,card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp [G.adj_comm]))
  have hsum : (∑ x ∈ S, (#(S.filter (G.Adj x)) + #(f x))) ≤
      ∑ x ∈ S, (q + if x ∈ bad then #L else 0) := by
    apply sum_le_sum
    intro x hx
    split_ifs with h
    · exact Nat.add_le_add (single x hx) (card_filter_le _ _)
    · exact (not_lt.mp (fun hh => h (mem_filter.mpr ⟨hx,hh⟩))).trans (Nat.le_add_right _ _)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (show bad ⊆ S from filter_subset _ _),
    sum_const,smul_eq_mul] at hsum
  rw [flip,← Nat.mul_assoc]
  exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsize) _)

end OutsideDegrees

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R3.H1 := by
  intro V G htf S hopt L hne hd q hq
  exact OutsideDegrees.pattern_bound G htf S hopt L hne hd q hq
