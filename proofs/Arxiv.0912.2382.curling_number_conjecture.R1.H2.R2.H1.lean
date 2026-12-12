import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R2

/-! Restarting after the final occurrence of a transient symbol. -/

namespace CurlRecur
open Arxiv.«0912.2382»


private theorem cut (P T : List ℤ) (c : ℤ) (hlen : P.length + 1 ≤ T.length)
    (hc : c ∉ T) : k (P ++ [c] ++ T) = k T := by
  set L := P ++ [c] ++ T with hL
  have hT : T ≠ [] := by
    intro h
    simp [h] at hlen
  have htail : T <:+ L := List.suffix_append _ _
  apply le_antisymm
  · by_cases htwo : 2 ≤ k L
    · obtain ⟨X, Y, hY, hrep⟩ := k_attained (htail.ne_nil hT)
      let R := (List.replicate (k L) Y).flatten
      have hR : R <:+ L := ⟨X, hrep.symm⟩
      have htotal : L.length = P.length + 1 + T.length := by
        rw [hL, List.length_append, List.length_append, List.length_singleton]
      have hlength := congrArg List.length hrep
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate_nat] at hlength
      have hsize : Y.length ≤ T.length := by
        have hcopies := Nat.mul_le_mul_right Y.length htwo
        omega
      have hlast : Y <:+ R := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k L ≠ 0 by omega)
        dsimp [R]
        rw [hr, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        exact List.suffix_append _ _
      have hyT : Y <:+ T := List.suffix_of_suffix_length_le (hlast.trans hR) htail hsize
      have hRc : c ∉ R := by
        intro h
        obtain ⟨Z, hZ, hcZ⟩ := List.mem_flatten.mp h
        have hZY := (List.mem_replicate.mp hZ).2
        exact hc (hyT.subset (hZY ▸ hcZ))
      have hRT : R <:+ T := by
        apply List.suffix_of_suffix_length_le hR htail
        by_contra! hlarge
        have hcut : c :: T <:+ L := by
          rw [hL, List.append_assoc]
          exact List.suffix_append P (c :: T)
        have hcutR : c :: T <:+ R :=
          List.suffix_of_suffix_length_le hcut hR (by simpa using hlarge)
        exact hRc (hcutR.subset (by simp))
      obtain ⟨W, hW⟩ := hRT
      exact le_csSup (bddAbove_exponents T) ⟨W, Y, hY, hW.symm⟩
    · have hone := one_le_k hT
      omega
  · obtain ⟨X, Y, hY, hrep⟩ := k_attained hT
    have hrepT : (List.replicate (k T) Y).flatten <:+ T := ⟨X, hrep.symm⟩
    obtain ⟨W, hW⟩ := hrepT.trans htail
    exact le_csSup (bddAbove_exponents L) ⟨W, Y, hY, hW.symm⟩



private theorem last_cut (L : List ℤ) (c : ℤ) (hc : c ∈ L) (N : ℕ)
    (hN : ∀ m, N ≤ m → (k (S L m) : ℤ) ≠ c) :
    ∃ j P T, S L j = P ++ [c] ++ T ∧ P.length + 1 ≤ T.length ∧ c ∉ T ∧
      (∀ m, (k (S L (j + m)) : ℤ) ≠ c) := by
  have hmem : ∀ n, c ∈ S L n := by
    intro n
    induction n with
    | zero => exact hc
    | succ n ih => exact List.mem_append_left _ ih
  have splitLast (W : List ℤ) (hw : c ∈ W) :
      ∃ P T, W = P ++ [c] ++ T ∧ c ∉ T := by
    induction W using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton W a ih =>
      by_cases ha : a = c
      · subst a
        exact ⟨W, [], by simp, by simp⟩
      · have hw' : c ∈ W := (List.mem_append.mp hw).resolve_right (by simp [Ne.symm ha])
        obtain ⟨P, T, hsplit, ht⟩ := ih hw'
        exact ⟨P, T ++ [a], by rw [hsplit, List.append_assoc], by simp [ht, Ne.symm ha]⟩
  obtain ⟨P, R, hsplit, hr⟩ := splitLast (S L N) (hmem N)
  have hextend : ∀ n, ∃ T, S L (N + n) = P ++ [c] ++ T ∧ n ≤ T.length ∧ c ∉ T := by
    intro n
    induction n with
    | zero => exact ⟨R, hsplit, Nat.zero_le _, hr⟩
    | succ n ih =>
      obtain ⟨T, hT, hlen, ht⟩ := ih
      have hne := hN (N + n) (Nat.le_add_right _ _)
      refine ⟨T ++ [(k (S L (N + n)) : ℤ)], ?_, ?_, ?_⟩
      · change S L (N + n) ++ [(k (S L (N + n)) : ℤ)] = _
        nth_rw 1 [hT]
        exact List.append_assoc _ _ _
      · simpa using Nat.succ_le_succ hlen
      · simp [ht, Ne.symm hne]
  obtain ⟨T, hT, hlen, ht⟩ := hextend (P.length + 1)
  exact ⟨N + (P.length + 1), P, T, hT, hlen, ht, fun m => hN _ (by omega)⟩


private theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j+m) := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp [S,ih]

private theorem restart
    (cut : ∀ (P T : List ℤ) (c : ℤ), P.length+1 ≤ T.length → c ∉ T → k (P++[c]++T)=k T)
    (last_cut : ∀ (L : List ℤ) (c : ℤ), c ∈ L → ∀ N : ℕ, (∀ m, N ≤ m → (k (S L m) : ℤ) ≠ c) →
      ∃ j P T, S L j=P++[c]++T ∧ P.length+1 ≤ T.length ∧ c ∉ T ∧ (∀ m, (k (S L (j+m)) : ℤ) ≠ c)) :
    OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R2.H1 := by
  intro L c N hL hn
  let V := S L N
  have hv (m : ℕ) : (k (S V m) : ℤ) ≠ c := by rw [show S V m=S L (N+m) from shift _ _ _]; exact hn _ (by omega)
  by_cases hc : c ∈ V
  · obtain ⟨j,P,T,he,hlen,hcT,_⟩ := last_cut V c hc 0 (fun m _ => hv m)
    have he' : S L (N+j) = P++[c]++T := (shift L N j).symm.trans he
    have inv (m : ℕ) : S L (N+j+m)=P++[c]++S T m ∧ c ∉ S T m := by
      induction m with
      | zero => simpa [S] using And.intro he' hcT
      | succ m ih =>
        have same : k (S L (N+j+m)) = k (S T m) := by
          rw [ih.1]; exact cut _ _ _ (by rw [S_length]; omega) ih.2
        have avoid := hn (N+j+m) (by omega)
        rw [same] at avoid
        constructor
        · change S L (N+j+m) ++ [(k (S L (N+j+m)) : ℤ)] = (P++[c]) ++ (S T m ++ [(k (S T m) : ℤ)])
          rw [same,ih.1,List.append_assoc]
        · simpa [S,ih.2,eq_comm] using avoid
    refine ⟨N+j,T,fun h => by simp [h] at hlen,?_,?_⟩
    · intro m; rw [(inv m).1]; exact (cut _ _ _ (by rw [S_length]; omega) (inv m).2).symm
    · intro m x hx
      exact ⟨fun heq => (inv m).2 (heq ▸ hx),(inv m).1 ▸ List.mem_append_right _ hx⟩
  · have ha (m : ℕ) : c ∉ S V m := by
      induction m with
      | zero => exact hc
      | succ m ih => simpa [S,ih,eq_comm] using hv m
    refine ⟨N,V,S_ne_nil hL N,fun m => congrArg k (shift L N m),?_⟩
    intro m x hx
    exact ⟨fun h => ha m (h ▸ hx),shift L N m ▸ hx⟩


end CurlRecur

open CurlRecur in
theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R2.H1 := restart cut last_cut
