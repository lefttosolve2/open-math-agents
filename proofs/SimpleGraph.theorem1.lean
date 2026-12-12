import FormalConjectures.Paper.DegreeSequencesTriangleFree
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
Shorter proof of `SimpleGraph.theorem1` (Erdős, Fajtlowicz & Staton 1991, Theorem 1).
Credit: @ohaventura
-/

open BigOperators
open scoped Finset

namespace OMAEFS1

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private lemma not_tri {G : SimpleGraph α} (h₁ : G.CliqueFree 3)
    {x y z : α} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  have h1 := G.ne_of_adj hxy; have h2 := G.ne_of_adj hxz; have h3 := G.ne_of_adj hyz
  refine h₁ {x, y, z} ⟨fun u hu v hv huv => ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact (huv rfl).elim
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact (huv rfl).elim
  · rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]

omit [DecidableEq α] in
private lemma sorted_equiv (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ e : Fin (Fintype.card α) ≃ α,
      ∀ i : Fin (Fintype.card α), G.degree (e i) = (G.degreeSequence).getD i.1 0 := by
  let L : List α := Finset.univ.toList.mergeSort (fun u v => decide (G.degree u ≤ G.degree v))
  have hp : L.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := hp.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : L.length = Fintype.card α := by
    rw [hp.length_eq, Finset.length_toList, Finset.card_univ]
  have hs : L.Pairwise (fun u v => G.degree u ≤ G.degree v) :=
    (List.pairwise_mergeSort (le := fun u v => decide (G.degree u ≤ G.degree v))
      (fun _ _ _ h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      Finset.univ.toList).imp fun h => of_decide_eq_true h
  have hmeq : L.map (fun v => G.degree v) = G.degreeSequence := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_map.mpr hs) (by simp [SimpleGraph.degreeSequence]) ?_
    rw [← Multiset.coe_eq_coe]
    have hL : (L : Multiset α) = Finset.univ.val := by
      simpa [Finset.coe_toList] using Multiset.coe_eq_coe.mpr hp
    rw [← Multiset.map_coe, hL]; simp [SimpleGraph.degreeSequence]
  have hbij : Function.Bijective (fun i : Fin (Fintype.card α) => L[i.1]'(by omega)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h), Fintype.card_fin _⟩
  refine ⟨Equiv.ofBijective _ hbij, fun i => ?_⟩
  change G.degree (L[i.1]'(by omega)) = G.degreeSequence.getD i.1 0
  rw [← hmeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen])]; simp

omit [DecidableEq α] in
private lemma mult_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h₂ : G.degreeSequenceMultiplicity = 2) :
    2 ≤ Fintype.card α ∧ ∀ d : ℕ, G.degreeSequence.count d ≤ 2 := by
  let ds := G.degreeSequence
  have hlen : ds.length = Fintype.card α := by simp [ds, SimpleGraph.degreeSequence]
  have hmax : (List.max? (ds.map (fun d => ds.count d))).getD 0 = 2 := h₂
  cases h : List.max? (ds.map (fun d => ds.count d)) with
  | none => simp [h] at hmax
  | some m =>
    have hm : m = 2 := by simpa [h] using hmax
    subst hm
    obtain ⟨d₀, _, hd₀⟩ := List.mem_map.mp (List.max?_mem h)
    refine ⟨by rw [← hlen, ← hd₀]; exact List.count_le_length, fun d => ?_⟩
    by_cases hmem : d ∈ ds
    · exact (List.max?_eq_some_iff.mp h).2 _ (List.mem_map_of_mem hmem)
    · rw [List.count_eq_zero.mpr hmem]; omega

private lemma step_two (ds : List ℕ) (hs : ds.Pairwise (· ≤ ·))
    (hc : ∀ d : ℕ, ds.count d ≤ 2) {i : ℕ} (hi : i + 2 < ds.length) :
    ds.getD i 0 + 1 ≤ ds.getD (i + 2) 0 := by
  have hi0 : i < ds.length := by omega
  have hi1 : i + 1 < ds.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  dsimp only [Option.getD_some]
  have h01 := List.pairwise_iff_getElem.mp hs i (i + 1) hi0 hi1 (by omega)
  have h12 := List.pairwise_iff_getElem.mp hs (i + 1) (i + 2) hi1 hi (by omega)
  by_contra hlt
  have heq02 : ds[i]'hi0 = ds[i + 2]'hi := by omega
  have heq01 : ds[i + 1]'hi1 = ds[i]'hi0 := by omega
  let x := ds[i]'hi0
  have hcnt : ds.count x =
      ((Finset.univ : Finset (Fin ds.length)).filter (fun j => ds[j.1] = x)).card := by
    rw [List.count_eq_countP]
    have hcp : ds.countP (· == x) =
        (List.finRange ds.length).countP (fun j : Fin ds.length => ds[j.1] == x) := by
      conv_lhs => rw [← List.map_getElem_finRange ds]
      rw [List.countP_map]; rfl
    rw [hcp, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange ds.length).filter _)]
    congr 1; ext j; simp [beq_iff_eq]
  have hsub : ({⟨i, hi0⟩, ⟨i + 1, hi1⟩, ⟨i + 2, hi⟩} : Finset (Fin ds.length)) ⊆
      Finset.univ.filter (fun j => ds[j.1] = x) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl | rfl
    · rfl
    · exact heq01
    · exact heq02.symm
  have h3 : ({⟨i, hi0⟩, ⟨i + 1, hi1⟩, ⟨i + 2, hi⟩} : Finset (Fin ds.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  have := Finset.card_le_card hsub; have := hc x; omega

private lemma jump_le {d : ℕ → ℕ} {n : ℕ}
    (hs : ∀ i, i + 2 < n → d i + 1 ≤ d (i + 2)) :
    ∀ t i, i + 2 * t < n → d i + t ≤ d (i + 2 * t) := by
  intro t; induction t with
  | zero => intro i _; simp
  | succ t ih =>
    intro i hi
    have := ih i (by omega); have := hs (i + 2 * t) (by omega)
    rw [show i + 2 * (t + 1) = (i + 2 * t) + 2 by ring]; omega

private lemma jump_eq {d : ℕ → ℕ} {n : ℕ}
    (hs : ∀ i, i + 2 < n → d i + 1 ≤ d (i + 2)) :
    ∀ t i, i + 2 * t < n → d (i + 2 * t) = d i + t →
      ∀ s < t, d (i + 2 * s + 2) = d (i + 2 * s) + 1 := by
  intro t; induction t with
  | zero => intro _ _ _ _ h; omega
  | succ t ih =>
    intro i hi heq s hlt
    have := jump_le hs t i (by omega); have := hs (i + 2 * t) (by omega)
    rw [show i + 2 * (t + 1) = (i + 2 * t) + 2 by ring] at heq
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | rfl
    · exact ih i (by omega) (by omega) s h
    · omega

private lemma compact_of_jumps {d : ℕ → ℕ} {n m t : ℕ}
    (hs : ∀ i, i + 2 < n → d i + 1 ≤ d (i + 2))
    (ht : 1 ≤ t) (hm : 2 * (t - 1) ≤ m) (hmn : m + 2 * t = n)
    (hpt : ∀ i ∈ Finset.Ico 0 m, d (i + 2 * t) = d i + t) :
    ∀ k, k + 2 < n → d (k + 2) = d k + 1 := by
  intro k hk
  by_cases hkm : k < m
  · simpa only [mul_zero, add_zero] using
      jump_eq hs t k (by omega) (hpt k (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hkm⟩)) 0 (by omega)
  · let i := k - 2 * (t - 1)
    have hst := jump_eq hs t i (by omega)
      (hpt i (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩)) (t - 1) (by omega)
    rwa [show i + 2 * (t - 1) = k by omega] at hst

private lemma shift_sum_lb {d : ℕ → ℕ} {n m t : ℕ}
    (hs : ∀ i, i + 2 < n → d i + 1 ≤ d (i + 2)) (hmn : m + 2 * t ≤ n) :
    (∑ i ∈ Finset.Ico 0 m, d i) + m * t ≤ ∑ i ∈ Finset.Ico 0 m, d (i + 2 * t) ∧
    ((∑ i ∈ Finset.Ico 0 m, d i) + m * t = ∑ i ∈ Finset.Ico 0 m, d (i + 2 * t) →
      ∀ i ∈ Finset.Ico 0 m, d (i + 2 * t) = d i + t) := by
  have hpt : ∀ i ∈ Finset.Ico 0 m, d i + t ≤ d (i + 2 * t) := fun i hi =>
    jump_le hs t i (by have := (Finset.mem_Ico.mp hi).2; omega)
  have hconst : ∑ _ ∈ Finset.Ico 0 m, t = m * t := by
    rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
  refine ⟨by rw [← hconst, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt, fun heq i hi => ?_⟩
  rw [← hconst, ← Finset.sum_add_distrib] at heq
  exact ((Finset.sum_eq_sum_iff_of_le hpt).mp heq i hi).symm

private lemma ico_shift (d : ℕ → ℕ) (m s : ℕ) :
    ∑ i ∈ Finset.Ico s (m + s), d i = ∑ i ∈ Finset.Ico 0 m, d (i + s) := by
  rw [show Finset.Ico s (m + s) = (Finset.Ico 0 m).image (· + s) by
    ext x; simp only [Finset.mem_Ico, Finset.mem_image]
    exact ⟨fun h => ⟨x - s, by omega, by omega⟩, fun ⟨y, hy, h⟩ => by omega⟩]
  exact Finset.sum_image fun _ _ _ _ h => Nat.add_right_cancel h

private def degIn (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) (v : α) : ℕ :=
  (G.neighborFinset v ∩ S).card

private lemma deg_sum_part (G : SimpleGraph α) [DecidableRel G.Adj]
    (B A : Finset α) (hd : Disjoint B A) (hu : B ∪ A = Finset.univ) :
    (∑ v ∈ A, G.degree v) + (∑ u ∈ B, degIn G B u) =
      (∑ u ∈ B, G.degree u) + (∑ v ∈ A, degIn G A v) := by
  have hsp : ∀ v : α, G.degree v = degIn G B v + degIn G A v := fun v => by
    unfold degIn
    rw [← Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd),
      ← Finset.inter_union_distrib_left, hu, Finset.inter_univ, G.card_neighborFinset_eq_degree]
  have hcr : ∑ v ∈ A, degIn G B v = ∑ u ∈ B, degIn G A u := by
    have h1 : ∀ v : α, ∀ S : Finset α, degIn G S v = ∑ u ∈ S, if G.Adj v u then 1 else 0 :=
      fun v S => by
        unfold degIn; rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp [G.adj_comm]
  have hA : ∑ v ∈ A, G.degree v = (∑ v ∈ A, degIn G B v) + ∑ v ∈ A, degIn G A v := by
    simp_rw [hsp]; exact Finset.sum_add_distrib
  have hB : ∑ u ∈ B, G.degree u = (∑ u ∈ B, degIn G B u) + ∑ u ∈ B, degIn G A u := by
    simp_rw [hsp]; exact Finset.sum_add_distrib
  omega

private lemma half_prod {p q a : ℕ} (hpq : p + q = a) :
    p * q ≤ (a / 2) * ((a + 1) / 2) ∧
    (p * q = (a / 2) * ((a + 1) / 2) → p ≤ (a + 1) / 2 ∧ q ≤ (a + 1) / 2) := by
  set k := a / 2
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · have hup : (a + 1) / 2 = k := by omega
    rw [hup]
    have hZ : (p : ℤ) + (q : ℤ) = 2 * (k : ℤ) := by omega
    refine ⟨by exact_mod_cast (show (p : ℤ) * q ≤ k * k by nlinarith [sq_nonneg ((p : ℤ) - k)]),
      fun heq => ?_⟩
    have hm : (p : ℤ) * q = k * k := by exact_mod_cast heq
    have : (p : ℤ) = k := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : ((p : ℤ) - k) ^ 2 = 0))
    omega
  · have hup : (a + 1) / 2 = k + 1 := by omega
    rw [hup]
    have hZ : (p : ℤ) + (q : ℤ) = 2 * (k : ℤ) + 1 := by omega
    have hsq : (2 * (p : ℤ) - (2 * k + 1)) ^ 2 ≥ 1 := by
      have h1' : (1 : ℤ) ≤ |2 * (p : ℤ) - (2 * k + 1)| := Int.one_le_abs (by omega)
      nlinarith [sq_abs (2 * (p : ℤ) - (2 * k + 1))]
    refine ⟨by exact_mod_cast (show (p : ℤ) * q ≤ k * (k + 1) by nlinarith), fun heq => ?_⟩
    have hm : (p : ℤ) * q = k * (k + 1) := by exact_mod_cast heq
    have : (2 * (p : ℤ) - (2 * k + 1) - 1) * (2 * (p : ℤ) - (2 * k + 1) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> omega

private lemma mantel_bip (G : SimpleGraph α) [DecidableRel G.Adj]
    (h₁ : G.CliqueFree 3) (B A : Finset α)
    (hBA_d : Disjoint B A) (hBA_u : B ∪ A = Finset.univ) (hA : 2 ≤ A.card) :
    (∑ v ∈ A, degIn G A v) ≤ 2 * (A.card / 2) * ((A.card + 1) / 2) ∧
    ((∑ v ∈ A, degIn G A v) = 2 * (A.card / 2) * ((A.card + 1) / 2) →
      (∑ u ∈ B, degIn G B u) = 0 →
      G.IsBipartite ∧ ∀ u ∈ B, G.degree u ≤ (A.card + 1) / 2) := by
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image A (degIn G A) (Finset.card_pos.mp (by omega))
  let N := G.neighborFinset x ∩ A
  let M := A \ N
  have hNM_d : Disjoint N M := Finset.disjoint_sdiff
  have hNM_u : N ∪ M = A := Finset.union_sdiff_of_subset Finset.inter_subset_right
  have hcs : N.card + M.card = A.card := by rw [← Finset.card_union_of_disjoint hNM_d, hNM_u]
  have hNi : ∀ u ∈ N, ∀ v ∈ N, ¬ G.Adj u v := fun u hu v hv huv =>
    not_tri h₁ ((G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu).1)
      ((G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hv).1) huv
  have hNsub : ∀ w ∈ N, G.neighborFinset w ∩ A ⊆ M := fun w hw u hu =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).2, fun huN =>
      hNi w hw u huN ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hu).1)⟩
  have hdN : ∀ w ∈ N, degIn G A w ≤ M.card := fun w hw => Finset.card_le_card (hNsub w hw)
  have hdM : ∀ u ∈ M, degIn G A u ≤ N.card := fun u hu => hxmax u (Finset.mem_sdiff.mp hu).1
  have hsp : ∑ v ∈ A, degIn G A v = (∑ w ∈ N, degIn G A w) + ∑ u ∈ M, degIn G A u := by
    rw [← hNM_u, Finset.sum_union hNM_d]
  have hsN : ∑ w ∈ N, degIn G A w ≤ N.card * M.card := by
    simpa using Finset.sum_le_sum hdN
  have hsM : ∑ u ∈ M, degIn G A u ≤ M.card * N.card := by
    simpa using Finset.sum_le_sum hdM
  obtain ⟨hpr, hpreq⟩ := half_prod hcs
  have hassoc : 2 * (A.card / 2) * ((A.card + 1) / 2) =
      2 * ((A.card / 2) * ((A.card + 1) / 2)) := mul_assoc _ _ _
  have hmc : M.card * N.card = N.card * M.card := mul_comm _ _
  refine ⟨by rw [hsp, hassoc]; omega, fun heq hSB => ?_⟩
  rw [hsp, hassoc] at heq
  have hdNeq : ∀ w ∈ N, degIn G A w = M.card :=
    (Finset.sum_eq_sum_iff_of_le hdN).mp (by rw [Finset.sum_const, smul_eq_mul]; omega)
  have hcomp : ∀ w ∈ N, ∀ u ∈ M, G.Adj w u := fun w hw u hu => by
    have hEq := Finset.eq_of_subset_of_card_le (hNsub w hw) (by rw [← hdNeq w hw]; rfl)
    exact (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp (hEq.symm ▸ hu)).1
  have hprod_eq : N.card * M.card = (A.card / 2) * ((A.card + 1) / 2) := by omega
  have hNp : 0 < N.card := Nat.pos_of_mul_pos_right
    (by rw [hprod_eq]; exact Nat.mul_pos (by omega) (by omega))
  have hMi : ∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hNp
    exact fun u hu v hv huv => not_tri h₁ (hcomp w₀ hw₀ u hu) (hcomp w₀ hw₀ v hv) huv
  have hBi : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv huv => by
    have h0 := (Finset.sum_eq_zero_iff.mp hSB) u hu
    have hpos : 0 < degIn G B u := Finset.card_pos.mpr
      ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv⟩⟩
    omega
  obtain ⟨hNle, hMle⟩ := hpreq (by omega)
  have hnoboth : ∀ u ∈ B, ¬ ((∃ x ∈ N, G.Adj u x) ∧ (∃ y ∈ M, G.Adj u y)) := by
    rintro u _ ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩; exact not_tri h₁ hua hub (hcomp a ha b hb)
  have hcases : ∀ v : α, v ∈ N ∨ v ∈ M ∨ v ∈ B := fun v => by
    rcases Finset.mem_union.mp (hBA_u.symm ▸ Finset.mem_univ v) with hB | hA'
    · exact Or.inr (Or.inr hB)
    · rcases Finset.mem_union.mp (hNM_u.symm ▸ hA') with hN | hM
      · exact Or.inl hN
      · exact Or.inr (Or.inl hM)
  have hBN : Disjoint B N := Disjoint.mono_right (hNM_u ▸ Finset.subset_union_left) hBA_d
  have hBM : Disjoint B M := Disjoint.mono_right (hNM_u ▸ Finset.subset_union_right) hBA_d
  refine ⟨?_, fun u huB => ?_⟩
  · classical
    let c : α → Fin 2 := fun v =>
      if v ∈ N then 0 else if v ∈ M then 1 else if ∃ x ∈ N, G.Adj v x then 1 else 0
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv => ?_⟩
    rcases hcases u with huN | huM | huB <;> rcases hcases v with hvN | hvM | hvB
    · exact (hNi u huN v hvN huv).elim
    · simp [c, huN, hvM, Finset.disjoint_right.mp hNM_d hvM]
    · simp [c, huN, Finset.disjoint_left.mp hBN hvB, Finset.disjoint_left.mp hBM hvB,
        show ∃ x ∈ N, G.Adj v x from ⟨u, huN, huv.symm⟩]
    · simp [c, huM, Finset.disjoint_right.mp hNM_d huM, hvN]
    · exact (hMi u huM v hvM huv).elim
    · simp [c, huM, Finset.disjoint_right.mp hNM_d huM, Finset.disjoint_left.mp hBN hvB,
        Finset.disjoint_left.mp hBM hvB,
        show ¬ ∃ x ∈ N, G.Adj v x from fun hN => hnoboth v hvB ⟨hN, ⟨u, huM, huv.symm⟩⟩]
    · simp [c, Finset.disjoint_left.mp hBN huB, Finset.disjoint_left.mp hBM huB,
        show ∃ x ∈ N, G.Adj u x from ⟨v, hvN, huv⟩, hvN]
    · simp [c, Finset.disjoint_left.mp hBN huB, Finset.disjoint_left.mp hBM huB,
        show ¬ ∃ x ∈ N, G.Adj u x from fun hN => hnoboth u huB ⟨hN, ⟨v, hvM, huv⟩⟩,
        hvM, Finset.disjoint_right.mp hNM_d hvM]
    · exact (hBi u huB v hvB huv).elim
  · rw [← G.card_neighborFinset_eq_degree]
    by_cases hHN : ∃ x ∈ N, G.Adj u x
    · refine (Finset.card_le_card fun w hw => ?_).trans hNle
      have huw := (G.mem_neighborFinset u w).mp hw
      rcases hcases w with hwN | hwM | hwB
      · exact hwN
      · exact (hnoboth u huB ⟨hHN, ⟨w, hwM, huw⟩⟩).elim
      · exact (hBi u huB w hwB huw).elim
    · refine (Finset.card_le_card fun w hw => ?_).trans hMle
      have huw := (G.mem_neighborFinset u w).mp hw
      rcases hcases w with hwN | hwM | hwB
      · exact (hHN ⟨w, hwN, huw⟩).elim
      · exact hwM
      · exact (hBi u huB w hwB huw).elim

end Helpers

end OMAEFS1

open OMAEFS1 in
theorem OMA.solution : type_of% @SimpleGraph.theorem1 := by
  intro α _ _ G h_conn _ h₁ h₂
  set n := Fintype.card α
  obtain ⟨hn2, hcnt⟩ := mult_two G h₂
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty α := inferInstance
  obtain ⟨e, he⟩ := sorted_equiv G
  let ds := G.degreeSequence
  have hds_len : ds.length = n := by simp [ds, SimpleGraph.degreeSequence, n]
  have hds_sorted : ds.Pairwise (· ≤ ·) := by simp [ds, SimpleGraph.degreeSequence]
  let d : ℕ → ℕ := fun k => ds.getD k 0
  have hd_mono : ∀ i j, i ≤ j → j < n → d i ≤ d j := fun i j hij hj => by
    have hi : i < ds.length := by omega
    have hj' : j < ds.length := by omega
    simp only [d, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj', Option.getD_some]
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hds_sorted i j hi hj' hlt
  have hd_pos : ∀ i, i < n → 0 < d i := fun i hi => by
    have h1 : G.degree (e ⟨i, hi⟩) = d i := he ⟨i, hi⟩
    have := h_conn.preconnected.degree_pos_of_nontrivial (e ⟨i, hi⟩); omega
  have hd_step : ∀ i, i + 2 < n → d i + 1 ≤ d (i + 2) := fun i hi =>
    step_two ds hds_sorted hcnt (by omega)
  have minDeg_d0 : d 0 = 1 → G.minDegree = 1 := fun hd0 => by
    have hle := (G.minDegree_le_degree (e ⟨0, by omega⟩)).trans
      (by simpa [d] using (he ⟨0, by omega⟩).trans hd0 |>.le)
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have := h_conn.preconnected.degree_pos_of_nontrivial v; omega
  by_cases hn_eq2 : n = 2
  · have hd0 : d 0 = 1 := by
      have := hd_pos 0 (by omega); have := G.degree_lt_card_verts (e ⟨0, by omega⟩)
      have : G.degree (e ⟨0, by omega⟩) = d 0 := he ⟨0, by omega⟩; omega
    refine ⟨⟨SimpleGraph.Coloring.mk (fun v => if v = e ⟨0, by omega⟩ then 0 else 1) fun {u v} huv => ?_⟩,
      minDeg_d0 hd0, fun k hk => by change k + 2 < n at hk; omega⟩
    have hall : ∀ w : α, w = e ⟨0, by omega⟩ ∨ w = e ⟨1, by omega⟩ := fun w => by
      rcases (show (e.symm w).val = 0 ∨ (e.symm w).val = 1 by omega) with h0 | h1
      · have hw : e.symm w = ⟨0, by omega⟩ := Fin.ext h0
        exact Or.inl (by simpa [hw] using (e.apply_symm_apply w).symm)
      · have hw : e.symm w = ⟨1, by omega⟩ := Fin.ext h1
        exact Or.inr (by simpa [hw] using (e.apply_symm_apply w).symm)
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl
    · exact (G.ne_of_adj huv rfl).elim
    · simp
    · simp
    · exact (G.ne_of_adj huv rfl).elim
  have hn3 : 3 ≤ n := by omega
  set b := n / 2 with hb_def
  set a := n - b with ha_def
  let B := Finset.univ.filter (fun v => (e.symm v).val < b)
  let A := Finset.univ.filter (fun v => b ≤ (e.symm v).val)
  have hBA_d : Disjoint B A := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hBA_u : B ∪ A = Finset.univ := by
    ext v; simp only [B, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge _ _
  have hB_img : B = (Finset.Ico 0 b).attach.image
      (fun i => e ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) := by
    ext v; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun hv => ⟨(e.symm v).val, ⟨Nat.zero_le _, hv⟩, by simp⟩, fun ⟨i, ⟨_, hi⟩, h⟩ => by subst h; simpa using hi⟩
  have hA_img : A = (Finset.Ico b n).attach.image (fun i => e ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩) := by
    ext v; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun hv => ⟨(e.symm v).val, ⟨hv, (e.symm v).isLt⟩, by simp⟩, fun ⟨i, ⟨hi, _⟩, h⟩ => by subst h; simpa using hi⟩
  have hA_card : A.card = a := by
    rw [hA_img, Finset.card_image_of_injective _ fun x y h => Subtype.ext (congrArg Fin.val (e.injective h)),
      Finset.card_attach, Nat.card_Ico]
  have hsumB : ∑ u ∈ B, G.degree u = ∑ i ∈ Finset.Ico 0 b, d i := by
    rw [hB_img, Finset.sum_image fun x _ y _ h => Subtype.ext (congrArg Fin.val (e.injective h))]
    conv_rhs => rw [← Finset.sum_attach (Finset.Ico 0 b) d]
    exact Finset.sum_congr rfl fun i _ => he ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩
  have hsumA : ∑ v ∈ A, G.degree v = ∑ i ∈ Finset.Ico b n, d i := by
    rw [hA_img, Finset.sum_image fun x _ y _ h => Subtype.ext (congrArg Fin.val (e.injective h))]
    conv_rhs => rw [← Finset.sum_attach (Finset.Ico b n) d]
    exact Finset.sum_congr rfl fun i _ => he ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩
  have hpart := deg_sum_part G B A hBA_d hBA_u
  rw [hsumA, hsumB] at hpart
  obtain ⟨hm_le, hm_eq⟩ := mantel_bip G h₁ B A hBA_d hBA_u (by rw [hA_card, ha_def, hb_def]; omega)
  rw [hA_card] at hm_le hm_eq
  obtain ⟨q, r, hn_qr, hr_lt⟩ : ∃ q r, n = 4 * q + r ∧ r < 4 :=
    ⟨n / 4, n % 4, (Nat.div_add_mod n 4).symm, Nat.mod_lt n (by decide)⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · have hn_eq : n = 4 * q := by omega
    have hb_eq : b = 2 * q := by rw [hb_def, hn_eq]; omega
    have ha_eq : a = 2 * q := by rw [ha_def, hn_eq, hb_eq]; omega
    have hbd : 2 * (a / 2) * ((a + 1) / 2) = 2 * q * q := by
      rw [show a / 2 = q by omega, show (a + 1) / 2 = q by omega]
    rw [hbd] at hm_le hm_eq
    rw [hb_eq, show n = 2 * q + 2 * q by omega, ico_shift d (2 * q) (2 * q)] at hpart
    obtain ⟨hlb, heq_fn⟩ := shift_sum_lb hd_step (m := 2 * q) (t := q) (by omega)
    have hSA : ∑ v ∈ A, degIn G A v = 2 * q * q := by omega
    have hSB : ∑ u ∈ B, degIn G B u = 0 := by omega
    obtain ⟨hbip, hdegB⟩ := hm_eq hSA hSB
    have hd0 : d 0 = 1 := by
      have h1 := hdegB (e ⟨2 * q - 1, by omega⟩) (by simp [B]; omega)
      have h2 : G.degree (e ⟨2 * q - 1, by omega⟩) = d (2 * q - 1) := he ⟨2 * q - 1, by omega⟩
      have := jump_le hd_step (q - 1) 0 (by omega)
      have := hd_mono (0 + 2 * (q - 1)) (2 * q - 1) (by omega) (by omega)
      have := hd_pos 0 (by omega)
      have : (a + 1) / 2 = q := by omega
      omega
    exact ⟨hbip, minDeg_d0 hd0, fun k hk =>
      compact_of_jumps hd_step (by omega) (by omega) (by omega) (heq_fn (by omega)) k hk⟩
  · have hn_eq : n = 4 * q + 1 := hn_qr
    have hb_eq : b = 2 * q := by rw [hb_def, hn_eq]; omega
    have ha_eq : a = 2 * q + 1 := by rw [ha_def, hn_eq, hb_eq]; omega
    have hbd : 2 * (a / 2) * ((a + 1) / 2) = 2 * q * q + 2 * q := by
      rw [show a / 2 = q by omega, show (a + 1) / 2 = q + 1 by omega]; ring
    rw [hbd] at hm_le
    have hsp : ∑ i ∈ Finset.Ico b n, d i =
        (∑ i ∈ Finset.Ico 0 (2 * q), d (i + 2 * q)) + d (4 * q) := by
      rw [hb_eq, hn_eq, show Finset.Ico (2 * q) (4 * q + 1) =
        insert (4 * q) (Finset.Ico (2 * q) (2 * q + 2 * q)) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega), add_comm, ico_shift d (2 * q) (2 * q)]
    obtain ⟨hlb, _⟩ := shift_sum_lb hd_step (m := 2 * q) (t := q) (by omega)
    have hlast := jump_le hd_step (2 * q) 0 (by omega)
    rw [show 0 + 2 * (2 * q) = 4 * q by ring] at hlast
    have := hd_pos 0 (by omega); rw [hsp, hb_eq] at hpart; omega
  · have hn_eq : n = 4 * q + 2 := hn_qr
    have hb_eq : b = 2 * q + 1 := by rw [hb_def, hn_eq]; omega
    have ha_eq : a = 2 * q + 1 := by rw [ha_def, hn_eq, hb_eq]; omega
    have hbd : 2 * (a / 2) * ((a + 1) / 2) = 2 * q * (q + 1) := by
      rw [show a / 2 = q by omega, show (a + 1) / 2 = q + 1 by omega]
    rw [hbd] at hm_le hm_eq
    have hspA : ∑ i ∈ Finset.Ico b n, d i =
        d (2 * q + 1) + ∑ i ∈ Finset.Ico 0 (2 * q), d (i + 2 * (q + 1)) := by
      rw [hb_eq, hn_eq, show Finset.Ico (2 * q + 1) (4 * q + 2) =
        insert (2 * q + 1) (Finset.Ico (2 * (q + 1)) (2 * q + 2 * (q + 1))) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega), ico_shift d (2 * q) (2 * (q + 1))]
    have hspB : ∑ i ∈ Finset.Ico 0 b, d i = (∑ i ∈ Finset.Ico 0 (2 * q), d i) + d (2 * q) := by
      rw [hb_eq, show Finset.Ico 0 (2 * q + 1) = insert (2 * q) (Finset.Ico 0 (2 * q)) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
    obtain ⟨hlb, heq_fn⟩ := shift_sum_lb hd_step (m := 2 * q) (t := q + 1) (by omega)
    have hmid := hd_mono (2 * q) (2 * q + 1) (by omega) (by omega)
    rw [hspA, hspB] at hpart
    have hSA : ∑ v ∈ A, degIn G A v = 2 * q * (q + 1) := by omega
    have hSB : ∑ u ∈ B, degIn G B u = 0 := by omega
    obtain ⟨hbip, hdegB⟩ := hm_eq hSA hSB
    have hd0 : d 0 = 1 := by
      have h1 := hdegB (e ⟨2 * q, by omega⟩) (by simp [B]; omega)
      have h2 : G.degree (e ⟨2 * q, by omega⟩) = d (2 * q) := he ⟨2 * q, by omega⟩
      have h3 := jump_le hd_step q 0 (by omega); rw [Nat.zero_add] at h3
      have := hd_pos 0 (by omega)
      have : (a + 1) / 2 = q + 1 := by omega
      omega
    exact ⟨hbip, minDeg_d0 hd0, fun k hk =>
      compact_of_jumps hd_step (by omega) (by omega) (by omega) (heq_fn (by omega)) k hk⟩
  · have hn_eq : n = 4 * q + 3 := hn_qr
    have hb_eq : b = 2 * q + 1 := by rw [hb_def, hn_eq]; omega
    have ha_eq : a = 2 * q + 2 := by rw [ha_def, hn_eq, hb_eq]; omega
    have hbd : 2 * (a / 2) * ((a + 1) / 2) = 2 * (q + 1) * (q + 1) := by
      rw [show a / 2 = q + 1 by omega, show (a + 1) / 2 = q + 1 by omega]
    rw [hbd] at hm_le hm_eq
    have hspA : ∑ i ∈ Finset.Ico b n, d i =
        d (2 * q + 1) + ∑ i ∈ Finset.Ico 0 (2 * q + 1), d (i + 2 * (q + 1)) := by
      rw [hb_eq, hn_eq, show Finset.Ico (2 * q + 1) (4 * q + 3) =
        insert (2 * q + 1) (Finset.Ico (2 * (q + 1)) ((2 * q + 1) + 2 * (q + 1))) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega), ico_shift d (2 * q + 1) (2 * (q + 1))]
    obtain ⟨hlb, heq_fn⟩ := shift_sum_lb hd_step (m := 2 * q + 1) (t := q + 1) (by omega)
    have hmid := jump_le hd_step q 1 (by omega)
    rw [show 1 + 2 * q = 2 * q + 1 by ring] at hmid
    have hp1 := hd_pos 1 (by omega)
    have hring : (2 * q + 1) * (q + 1) + (q + 1) = 2 * (q + 1) * (q + 1) := by ring
    rw [hspA, hb_eq] at hpart
    have hSA : ∑ v ∈ A, degIn G A v = 2 * (q + 1) * (q + 1) := by omega
    have hSB : ∑ u ∈ B, degIn G B u = 0 := by omega
    obtain ⟨hbip, _⟩ := hm_eq hSA hSB
    have hd0 : d 0 = 1 := by
      have := hd_mono 0 1 (by omega) (by omega)
      have := hd_pos 0 (by omega)
      omega
    exact ⟨hbip, minDeg_d0 hd0, fun k hk =>
      compact_of_jumps hd_step (by omega) (by omega) (by omega) (heq_fn (by omega)) k hk⟩
