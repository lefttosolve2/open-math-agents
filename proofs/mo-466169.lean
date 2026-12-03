import OMAStatements.S_mo_466169
import Mathlib

namespace OMA.S_mo_466169.Proof

open OMA.S_mo_466169

private lemma card_filter_not_mem {n : ℕ} (i₀ : Fin n) :
    (Finset.univ.filter (fun A : Finset (Fin n) => i₀ ∉ A)).card = 2 ^ (n - 1) := by
  let S0 := Finset.univ.filter (fun A : Finset (Fin n) => i₀ ∉ A)
  let S1 := Finset.univ.filter (fun A : Finset (Fin n) => i₀ ∈ A)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro A h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact h0 h1
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext A
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun A _ => insert i₀ A) ?_ ?_ ?_
    · intro A hA
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_insert_self i₀ A
    · intro A hA B hB hAB
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      have := congr_arg (fun X => X.erase i₀) hAB
      simpa [Finset.erase_insert hA, Finset.erase_insert hB] using this
    · intro B hB
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨B.erase i₀, ?_, Finset.insert_erase hB⟩
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.notMem_erase i₀ B
  have htot : S0.card + S1.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact i₀.elim0)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  change S0.card = 2 ^ (n - 1)
  omega

private lemma card_filter_parity_ne {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let S0 := Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)
  let S1 := Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 = n % 2)
  let flip : Finset (Fin n) → Finset (Fin n) :=
    fun A => if i₀ ∈ A then A.erase i₀ else insert i₀ A
  have hflip_invol : ∀ A, flip (flip A) = A := by
    intro A
    by_cases h : i₀ ∈ A
    · simp only [flip, h, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase h]
    · simp only [flip, h, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert h]
  have hflip_card : ∀ A, (flip A).card % 2 ≠ A.card % 2 := by
    intro A
    by_cases h : i₀ ∈ A
    · simp only [flip, h, ↓reduceIte]
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨i₀, h⟩
      rw [Finset.card_erase_of_mem h]
      omega
    · simp only [flip, h, ↓reduceIte, Finset.card_insert_of_notMem h]
      omega
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro A h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact h0 h1
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext A
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ne_or_eq _ _
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun A _ => flip A) ?_ ?_ ?_
    · intro A hA
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      have hfc := hflip_card A
      omega
    · intro A _ B _ hAB
      have := congr_arg flip hAB
      rwa [hflip_invol, hflip_invol] at this
    · intro B hB
      refine ⟨flip B, ?_, hflip_invol B⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      have hfc := hflip_card B
      omega
  have htot : S0.card + S1.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  change S0.card = 2 ^ (n - 1)
  omega

private lemma lower_bound {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Finset (Fin n))) (hS : 2 ^ (n - 1) < S.card) :
    1 ≤ min (maxInDeg S) (maxOutDeg S) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let T := Finset.univ.filter (fun A : Finset (Fin n) => i₀ ∉ A)
  have hTcard : T.card = 2 ^ (n - 1) := card_filter_not_mem i₀
  have hmaps : ∀ A ∈ S, A.erase i₀ ∈ T := by
    intro A _
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.notMem_erase i₀ A
  obtain ⟨A, hAS, B, hBS, hABne, herase⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega : T.card < S.card) hmaps
  have hex_edge : ∃ u ∈ S, ∃ v ∈ S, dirEdge u v := by
    by_cases hA : i₀ ∈ A
    · by_cases hB : i₀ ∈ B
      · exfalso
        apply hABne
        rw [← Finset.insert_erase hA, ← Finset.insert_erase hB, herase]
      · refine ⟨B, hBS, A, hAS, i₀, hB, ?_⟩
        rw [← Finset.insert_erase hA, herase, Finset.erase_eq_of_notMem hB]
    · by_cases hB : i₀ ∈ B
      · refine ⟨A, hAS, B, hBS, i₀, hA, ?_⟩
        rw [← Finset.insert_erase hB, ← herase, Finset.erase_eq_of_notMem hA]
      · exfalso
        apply hABne
        rw [← Finset.erase_eq_of_notMem hA, ← Finset.erase_eq_of_notMem hB, herase]
  obtain ⟨u, huS, v, hvS, huv⟩ := hex_edge
  have hin : 1 ≤ maxInDeg S := by
    have h1 : 1 ≤ inDeg S v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, huv⟩⟩
    exact le_trans h1 (Finset.le_sup (f := inDeg S) hvS)
  have hout : 1 ≤ maxOutDeg S := by
    have h1 : 1 ≤ outDeg S u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, huv⟩⟩
    exact le_trans h1 (Finset.le_sup (f := outDeg S) huS)
  exact le_min hin hout

end OMA.S_mo_466169.Proof

theorem OMA.solution : type_of% @OMA.S_mo_466169.main := by
  intro n hn
  open OMA.S_mo_466169 OMA.S_mo_466169.Proof in
  refine ⟨fun S hS => lower_bound hn S hS, ?_⟩
  let S0 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)
  let U : Finset (Fin n) := Finset.univ
  have hU_not : U ∉ S0 := by
    simp [S0, U]
  let S : Finset (Finset (Fin n)) := insert U S0
  have hScard : S.card = 2 ^ (n - 1) + 1 := by
    rw [Finset.card_insert_of_notMem hU_not, card_filter_parity_ne hn]
  refine ⟨S, hScard, ?_⟩
  have hge : 1 ≤ min (maxInDeg S) (maxOutDeg S) := lower_bound hn S (by omega)
  have hout_le : maxOutDeg S ≤ 1 := by
    unfold maxOutDeg
    rw [Finset.sup_le_iff]
    intro v hv
    unfold outDeg
    have hsub : S.filter (fun w => dirEdge v w) ⊆ {U} := by
      intro w hw
      rw [Finset.mem_singleton]
      simp only [Finset.mem_filter] at hw
      obtain ⟨hwS, i, hi_not, rfl⟩ := hw
      have hv_ne_U : v ≠ U := by
        rintro rfl
        exact hi_not (Finset.mem_univ i)
      have hvS0 : v ∈ S0 := (Finset.mem_insert.mp hv).resolve_left hv_ne_U
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hvS0
      have hw_not_S0 : insert i v ∉ S0 := by
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_insert_of_notMem hi_not]
        omega
      exact (Finset.mem_insert.mp hwS).resolve_right hw_not_S0
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hle : min (maxInDeg S) (maxOutDeg S) ≤ 1 := le_trans (min_le_right _ _) hout_le
  omega
