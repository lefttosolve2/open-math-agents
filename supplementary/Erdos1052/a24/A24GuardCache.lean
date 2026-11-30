import A24UniformGuard

namespace Erdos1052.Fifth73.Search
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
private def block0 : List ℕ := [1000777, 1082381, 1108561, 1178549, 1192837, 1244797, 1248209, 1330237, 1420253, 1460341]
private theorem block0_ok : ∀ q ∈ block0, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block1 : List ℕ := [1469189, 1515541, 1534289, 1537013, 1708169, 1768537, 1806901, 1814737, 1836053, 1899301]
private theorem block1_ok : ∀ q ∈ block1, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block2 : List ℕ := [1954717, 2334961, 2511637, 2574181, 2601481, 2740141, 2834581, 2853661, 3116077, 3248701]
private theorem block2_ok : ∀ q ∈ block2, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block3 : List ℕ := [3403441, 3723721, 3889261, 3990449, 4503001, 4648201, 4832941, 5377289, 5501189, 5541121]
private theorem block3_ok : ∀ q ∈ block3, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block4 : List ℕ := [6110549, 6226921, 6293249, 6778229, 6848701, 6878341, 6922921, 7956061, 8084221, 8197201]
private theorem block4_ok : ∀ q ∈ block4, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block5 : List ℕ := [8824201, 8993041, 9197761, 9456901, 10401361, 11143921, 11524801, 12545041, 12605221, 13944481]
private theorem block5_ok : ∀ q ∈ block5, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block6 : List ℕ := [14802241, 16068781, 17105401, 18174421, 18611101, 19350421, 19851301, 20028121, 20231161, 21654781]
private theorem block6_ok : ∀ q ∈ block6, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block7 : List ℕ := [23317621, 23399641, 24985381, 28042561, 28433341, 28796461, 29498881, 29961541, 30646621, 32072041]
private theorem block7_ok : ∀ q ∈ block7, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block8 : List ℕ := [32554381, 32715961, 34188181, 34686121, 38377561, 39970741, 40221481, 40869841, 40942201, 41486941]
private theorem block8_ok : ∀ q ∈ block8, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def block9 : List ℕ := [42698041]
private theorem block9_ok : ∀ q ∈ block9, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by decide +kernel
private def nonDonors : List ℕ := block0 ++ (block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ (block6 ++ (block7 ++ (block8 ++ (block9)))))))))
private theorem nonDonors_ok : ∀ q ∈ nonDonors, ∀ i : Fin 5, PrivateFactor.squareIter q (seed i) 17 ≠ 1 := by
  simp only [nonDonors,List.forall_mem_append]
  exact ⟨block0_ok,block1_ok,block2_ok,block3_ok,block4_ok,block5_ok,block6_ok,block7_ok,block8_ok,block9_ok⟩

def fastMay (i : Fin 5) (q : ℕ) : Bool :=
  if q ≤ 1000000 || labels.contains q || nonDonors.contains q then (witnessTags i).contains q
  else mayWitness i q

theorem fastMay_eq : fastMay = mayWitness := by
  funext i q
  unfold fastMay
  split_ifs with h
  · simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    rcases h with (le|label)|non
    · simp [mayWitness,not_lt_of_ge le]
    · simp [mayWitness,label]
    · simp [mayWitness,beq_eq_false_iff_ne.mpr (nonDonors_ok q non i)]
  · rfl

def fastRejects (s : State) : Bool :=
  let remaining := s.slots-(owed uniformData s).length
  if 5 ≤ remaining then false else
    decide (remaining < ((List.finRange 5).filter (fun i =>
      !(seenForWitness s).any (fastMay i))).length)

theorem fastRejects_eq : fastRejects=rejectsMissing := by
  funext s
  unfold fastRejects
  rw [fastMay_eq]
  dsimp only
  split_ifs with h
  · have len : (missingWitness s).length ≤ 5 := by
      exact (List.length_filter_le _ _).trans (by simp)
    symm
    exact decide_eq_false (Nat.not_lt_of_ge (len.trans h))
  · rfl
end Erdos1052.Fifth73.Search
