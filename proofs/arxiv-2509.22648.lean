import OMAStatements.S_arxiv_2509_22648

open OMA.S_arxiv_2509_22648

private def base (M t : Nat) : List Nat := [M+1,M+1,M] ++ List.replicate (t+1) M

private def family (M t n : Nat) : List Nat :=
  [M+n+1,M+n+1,M+n] ++ List.replicate (t+1) M ++ List.replicate n 2

private def outerPart (M t : Nat) : List Nat :=
  List.replicate t (2*M) ++ [M+4,M+4,M+4,M+4,M+4,M+2,M+2,M]

private theorem sorted_parts {m : Nat} (hm : 9 ≤ m) (t n : Nat) :
    IsPartition (family m t n) := by
  have hm2 : 2 ≤ m := by omega
  simp [IsPartition, family, List.pairwise_append, List.pairwise_cons, hm2,
    show 0 < m by omega, List.pairwise_replicate] <;> omega

private theorem padded_grow {m : Nat} (hm : 9 ≤ m) (t n : Nat) :
    asPartition (grow (base m t) [2] [1,1,1] n) = some (family m t n) := by
  have hr : (List.replicate n [2]).flatten = List.replicate n 2 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have hm2 : 2 ≤ m := by omega
  have hsort : ((base m t ++ List.replicate n 2).mergeSort (· ≥ ·)) =
      base m t ++ List.replicate n 2 := by
    apply List.mergeSort_of_pairwise
    simp [base, List.pairwise_append, List.pairwise_cons, hm2, show 1 ≤ m by omega]
  have hpad : ([1,1,1] : List Int).length - (base m t ++ List.replicate n 2).length = 0 := by
    simp [base]
  rw [grow, hr, hsort, hpad, List.replicate_zero, List.append_nil]
  have h : ((base m t ++ List.replicate n 2).mapIdx
      fun j (x : Nat) => Int.ofNat x + Int.ofNat n * ([1,1,1] : List Int)[j]?.getD 0) =
      (family m t n).map Int.ofNat := by
    have hmap (l : List Nat) : l.mapIdx (fun _ x => Int.ofNat x) = l.map Int.ofNat := by
      induction l with
      | nil => rfl
      | cons x xs ih => rw [List.mapIdx_cons, List.map_cons]; exact congrArg (Int.ofNat x :: ·) ih
    simp [base, family, List.mapIdx_cons, Int.add_assoc, Int.add_left_comm, Int.add_comm]
    rw [show List.mapIdx (fun _ (x : Nat) => (x : Int)) (List.replicate (t+1) m ++ List.replicate n 2) =
        (List.replicate (t+1) m ++ List.replicate n 2).map Int.ofNat from hmap _]
    simp
  rw [h]
  have ht := (sorted_parts hm t n)
  have hsortZ : ((family m t n).map Int.ofNat).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact ht.1.imp (fun h => Int.ofNat_le.mpr h)
  simpa [asPartition, hsortZ, List.filter_eq_self, Function.comp_def] using ht.2

private theorem rect_outer_22 (M t : Nat) (hM : 9 ≤ M) :
    complement (t+8) (2*M) (family M t 2) =
      [2*M, 2*M, 2*M-2, 2*M-2] ++ List.replicate t M ++ [M, M-2, M-2-1, M-2-1] := by
  have hlen : t+8 - (t+4+2) = 2 := by omega
  simp [complement, family, hlen, List.reverse_append, List.replicate_succ, List.append_assoc]
  simp only [show 2*M-M = M by omega,
    show 2*M-(M+2) = M-2 by omega, show 2*M-(M+2+1) = M-2-1 by omega,
    show 2*M-(M+3) = M-3 by omega, show 2*M-(M+3+1) = M-3-1 by omega, show M-2-1 = M-3 by omega]

private theorem rect_inner_22 (M t : Nat) :
    family M t 2 ++ List.replicate (t+8-(family M t 2).length) 0 =
      [M+2+1, M+2+1, M+2, M] ++ List.replicate t M ++ [2, 2, 0, 0] := by
  have hlen : t+8 - (t+4+2) = 2 := by omega
  simp [family, hlen, List.replicate_succ, List.append_assoc]

private theorem rect_outer_13 (M t : Nat) (hM : 9 ≤ M) :
    complement (t+8) (2*M) (family M t 3) =
      [2*M, 2*M-2, 2*M-2, 2*M-2] ++ List.replicate t M ++ [M, M-3, M-3-1, M-3-1] := by
  have hlen : t+8 - (t+4+3) = 1 := by omega
  simp [complement, family, hlen, List.reverse_append, List.replicate_succ, List.append_assoc]
  simp only [show 2*M-M = M by omega,
    show 2*M-(M+2) = M-2 by omega, show 2*M-(M+2+1) = M-2-1 by omega,
    show 2*M-(M+3) = M-3 by omega, show 2*M-(M+3+1) = M-3-1 by omega, show M-2-1 = M-3 by omega]

private theorem rect_inner_13 (M t : Nat) :
    family M t 1 ++ List.replicate (t+8-(family M t 1).length) 0 =
      [M+1+1, M+1+1, M+1, M] ++ List.replicate t M ++ [2, 0, 0, 0] := by
  have hlen : t+8 - (t+4+1) = 3 := by omega
  simp [family, hlen, List.replicate_succ, List.append_assoc]

private theorem rect_content (M t : Nat) :
    complement (t+8) (2*M) (outerPart M t) =
      [M,M-2,M-2,M-4,M-4,M-4,M-4,M-4] ++ List.replicate t 0 := by
  simp [complement, outerPart, List.reverse_append, List.append_assoc]
  congr <;> omega

private theorem zip_blocks (a b c d : List (Nat)) (M t : Nat) (h : a.length = c.length) :
    (a ++ List.replicate t M ++ b).zip (c ++ List.replicate t M ++ d) =
    a.zip c ++ List.replicate t (M,M) ++ b.zip d := by
  rw [List.append_assoc, List.append_assoc, List.zip_append h,
    List.zip_append (by simp : (List.replicate t M).length = (List.replicate t M).length)]
  simp [List.append_assoc]

private theorem min_sub (M a b : Nat) : min (M-a) (M-b) = M-max a b := by omega

private theorem diagonal_22 (M : Nat) (hM : 9 ≤ M) :
    forcedDiagonal [M-3, M-3, M-4, M-2, M-2, M-4, M-3, M-3] [M, M-2, M-2, M-4, M-4, M-4, M-4, M-4] = M-8 := by
  simp only [forcedDiagonal, List.mapIdx_cons, List.mapIdx_nil, List.headD_cons, frontSum,
    List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, List.foldl_cons, List.foldl_nil]
  have hs : M = M-0 := by omega
  have e0 : ((M-3) + (0)) - (0) = M-3 := by omega
  have e1 : ((M-3) + ((M-3) + (0))) - ((M) + (0)) = M-6 := by omega
  have e2 : ((M-3) + ((M-3) + ((M-4) + (0)))) - ((M) + ((M-2) + (0))) = M-8 := by omega
  have e3 : ((M-3) + ((M-3) + ((M-4) + ((M-2) + (0))))) - ((M) + ((M-2) + ((M-2) + (0)))) = M-8 := by omega
  have e4 : ((M-3) + ((M-3) + ((M-4) + ((M-2) + ((M-2) + (0)))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + (0))))) = M-6 := by omega
  have e5 : ((M-3) + ((M-3) + ((M-4) + ((M-2) + ((M-2) + ((M-4) + (0))))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + ((M-4) + (0)))))) = M-6 := by omega
  have e6 : ((M-3) + ((M-3) + ((M-4) + ((M-2) + ((M-2) + ((M-4) + ((M-3) + (0)))))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + ((M-4) + ((M-4) + (0))))))) = M-5 := by omega
  have e7 : ((M-3) + ((M-3) + ((M-4) + ((M-2) + ((M-2) + ((M-4) + ((M-3) + ((M-3) + (0))))))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + ((M-4) + ((M-4) + ((M-4) + (0)))))))) = M-4 := by omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp [min_sub]

set_option maxHeartbeats 4000000 in
private theorem rect_coeff_22 (M t : Nat) (hM : 9 ≤ M) :
    lr (t+8) (2*M) (family M t 2) (family M t 2) (outerPart M t) = 4 := by
  rw [lr, tableauCount, rect_outer_22 M t hM, rect_inner_22, rect_content, zip_blocks _ _ _ _ M t (by rfl)]
  simp [countDiagram, List.zip, rowGaps, diagonal_22 M hM, min_sub,
    show (0)-(0) = 0 by omega,
    show (2)-(0) = 2 by omega,
    show (2)-(2) = 0 by omega,
    show (M+2)-(M) = 2 by omega,
    show (M+2+1)-(M+2) = 1 by omega,
    show (M+2+1)-(M+2+1) = 0 by omega,
    show 0 < M by omega,
    show 0 < M-2 by omega,
    show 0 < M-2-1 by omega,
    show 0 < M-4 by omega,
    show 2 < M by omega,
    show 2 < M-2 by omega,
    show 2*M-(M+2+1) = M-3 by omega,
    show 2*M-2-(M) = M-2 by omega,
    show 2*M-2-(M+2) = M-4 by omega,
    show M < 2*M-2 by omega,
    show M ≤ M by omega,
    show M+2 < 2*M-2 by omega,
    show M+2+1 < 2*M by omega,
    show M-(2) = M-2 by omega,
    show M-(M-8) = 8 by omega,
    show M-0-(M-8) = 8 by omega,
    show M-2-(2) = M-4 by omega,
    show M-2-(M-8) = 6 by omega,
    show M-2-1-(0) = M-3 by omega,
    show M-3-(M-8) = 5 by omega,
    show M-4-(M-8) = 4 by omega,
    show ¬ (2*M < M+2+1) by omega,
    show ¬ (2*M ≤ M+2+1) by omega,
    show ¬ (2*M-2 < M) by omega,
    show ¬ (2*M-2 < M+2) by omega,
    show ¬ (2*M-2 ≤ M+2) by omega,
    show ¬ (2*M-2 ≤ M+2+1) by omega,
    show ¬ (M < 2) by omega,
    show ¬ (M-2 < 2) by omega,
    show ¬ (M-2 ≤ 2) by omega,
    show ¬ (M-2-1 < 0) by omega,
    show ¬ (M-2-1 ≤ 0) by omega,
    show ¬ (M-2-1 ≤ 2) by omega]
  decide

private theorem diagonal_13 (M : Nat) (hM : 9 ≤ M) :
    forcedDiagonal [M-2, M-4, M-3, M-2, M-2, M-3, M-4, M-4] [M, M-2, M-2, M-4, M-4, M-4, M-4, M-4] = M-7 := by
  simp only [forcedDiagonal, List.mapIdx_cons, List.mapIdx_nil, List.headD_cons, frontSum,
    List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, List.foldl_cons, List.foldl_nil]
  have hs : M = M-0 := by omega
  have e0 : ((M-2) + (0)) - (0) = M-2 := by omega
  have e1 : ((M-2) + ((M-4) + (0))) - ((M) + (0)) = M-6 := by omega
  have e2 : ((M-2) + ((M-4) + ((M-3) + (0)))) - ((M) + ((M-2) + (0))) = M-7 := by omega
  have e3 : ((M-2) + ((M-4) + ((M-3) + ((M-2) + (0))))) - ((M) + ((M-2) + ((M-2) + (0)))) = M-7 := by omega
  have e4 : ((M-2) + ((M-4) + ((M-3) + ((M-2) + ((M-2) + (0)))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + (0))))) = M-5 := by omega
  have e5 : ((M-2) + ((M-4) + ((M-3) + ((M-2) + ((M-2) + ((M-3) + (0))))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + ((M-4) + (0)))))) = M-4 := by omega
  have e6 : ((M-2) + ((M-4) + ((M-3) + ((M-2) + ((M-2) + ((M-3) + ((M-4) + (0)))))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + ((M-4) + ((M-4) + (0))))))) = M-4 := by omega
  have e7 : ((M-2) + ((M-4) + ((M-3) + ((M-2) + ((M-2) + ((M-3) + ((M-4) + ((M-4) + (0))))))))) - ((M) + ((M-2) + ((M-2) + ((M-4) + ((M-4) + ((M-4) + ((M-4) + (0)))))))) = M-4 := by omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp [min_sub]

set_option maxHeartbeats 4000000 in
private theorem rect_coeff_13 (M t : Nat) (hM : 9 ≤ M) :
    lr (t+8) (2*M) (family M t 1) (family M t 3) (outerPart M t) = 6 := by
  rw [lr, tableauCount, rect_outer_13 M t hM, rect_inner_13, rect_content, zip_blocks _ _ _ _ M t (by rfl)]
  simp [countDiagram, List.zip, rowGaps, diagonal_13 M hM, min_sub,
    show (0)-(0) = 0 by omega,
    show (2)-(0) = 2 by omega,
    show (M+1)-(M) = 1 by omega,
    show (M+1+1)-(M+1) = 1 by omega,
    show (M+1+1)-(M+1+1) = 0 by omega,
    show 0 < M by omega,
    show 0 < M-2 by omega,
    show 0 < M-3 by omega,
    show 0 < M-3-1 by omega,
    show 0 < M-4 by omega,
    show 2 < M by omega,
    show 2*M-(M+1+1) = M-2 by omega,
    show 2*M-2-(M) = M-2 by omega,
    show 2*M-2-(M+1) = M-3 by omega,
    show 2*M-2-(M+1+1) = M-4 by omega,
    show M < 2*M-2 by omega,
    show M ≤ M by omega,
    show M+1 < 2*M-2 by omega,
    show M+1+1 < 2*M by omega,
    show M+1+1 < 2*M-2 by omega,
    show M-(2) = M-2 by omega,
    show M-(M-7) = 7 by omega,
    show M-0-(M-7) = 7 by omega,
    show M-2-(M-7) = 5 by omega,
    show M-3-(0) = M-3 by omega,
    show M-3-(M-7) = 4 by omega,
    show M-3-1-(0) = M-4 by omega,
    show M-4-(M-7) = 3 by omega,
    show ¬ (2*M < M+1+1) by omega,
    show ¬ (2*M-2 < M) by omega,
    show ¬ (2*M-2 < M+1) by omega,
    show ¬ (2*M-2 < M+1+1) by omega,
    show ¬ (2*M-2 ≤ M+1) by omega,
    show ¬ (2*M-2 ≤ M+1+1) by omega,
    show ¬ (M < 2) by omega,
    show ¬ (M-3 < 0) by omega,
    show ¬ (M-3 ≤ 2) by omega,
    show ¬ (M-3-1 < 0) by omega,
    show ¬ (M-3-1 ≤ 0) by omega]
  decide

private theorem outer_partition (M t : Nat) (hM : 9 ≤ M) : IsPartition (outerPart M t) := by
  simp [outerPart, IsPartition, List.pairwise_append, List.pairwise_cons,
    show 0 < M by omega, show M+4 ≤ 2*M by omega,
    show M+2 ≤ 2*M by omega, show M ≤ 2*M by omega] <;> omega

private theorem outer_fits (M t : Nat) (hM : 9 ≤ M) :
    Fits (t+8) (2*M) (outerPart M t) := by
  simp [outerPart, Fits, show M+4 ≤ 2*M by omega,
    show M+2 ≤ 2*M by omega, show M ≤ 2*M by omega] <;> omega

private theorem family_fits (M t n : Nat) (hM : 9 ≤ M) (hn : n ≤ 3) :
    Fits (t+8) (2*M) (family M t n) := by
  simp [family, Fits, show M+n+1 ≤ 2*M by omega, show M+n ≤ 2*M by omega,
    show M ≤ 2*M by omega, show 2 ≤ 2*M by omega] <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_22648.main) := by
  intro h
  obtain ⟨L, W, h⟩ := h [1,1,1] [2] (by simp [IsPartition])
  let M := max 9 W
  have hM : 9 ≤ M := Nat.le_max_left _ _
  have hbase : IsPartition (base M L) := by
    simpa [base, family] using sorted_parts hM L 0
  have hlen : L ≤ (base M L).length := by
    simp [base]
    omega
  have hmin : W ≤ (base M L).getLastD 0 := by
    have hl : (base M L).getLast? = some M := by
      simp only [base, List.getLast?_append, List.getLast?_replicate, Nat.add_one_ne_zero,
        if_false, Option.some_or]
    change W ≤ (base M L).getLast?.getD 0
    rw [hl]
    exact Nat.le_max_right 9 W
  specialize h (base M L) hbase hlen hmin 2 0 (L+8) (2*M) (by decide)
    (outerPart M L) (outer_partition M L hM) (outer_fits M L hM)
  change OptionFits _ _ (asPartition (grow _ [2] [1,1,1] 1)) →
    OptionFits _ _ (asPartition (grow _ [2] [1,1,1] 2)) →
    OptionFits _ _ (asPartition (grow _ [2] [1,1,1] 2)) →
    OptionFits _ _ (asPartition (grow _ [2] [1,1,1] 3)) → _ at h
  simp only [padded_grow hM L] at h
  have hf (n : Nat) (hn : n ≤ 3) : OptionFits (L+8) (2*M) (some (family M L n)) := by
    intro mu hmu
    injection hmu with he
    subst mu
    exact family_fits M L n hM hn
  have hc := h (hf 1 (by decide)) (hf 2 (by decide)) (hf 2 (by decide)) (hf 3 (by decide))
  change lr (L+8) (2*M) (family M L 1) (family M L 3) (outerPart M L) ≤
    lr (L+8) (2*M) (family M L 2) (family M L 2) (outerPart M L) at hc
  rw [rect_coeff_13 M L hM, rect_coeff_22 M L hM] at hc
  omega
