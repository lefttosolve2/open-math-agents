import OMAReductions.R_arxiv_2609_08012_R1_H1_R1
import Mathlib

-- Reference: google-deepmind/formal-papers-2026 (arxiv/2609.08012)
-- Credit: @Oceanswave

/-!
Proof of `OMA.R_arxiv_2609_08012_R1_H1_R1.H1`: counting labelled copies of the 3-edge path `P_4`
in graphs of average degree `d ≥ 2`.

Every non-star 3-edge 2-uniform tight tree on `Fin 4` is a path `v₀ - v₁ - v₂ - v₃`. Fibering
labelled embeddings over the middle oriented edge `(b, c)` yields at least
`(deg b - 1) * (deg c - 1) - min (deg b - 1) (deg c - 1)` copies per oriented edge. Using the
pointwise reciprocal-tangent bound
`(x - 1) * (y - 1) - min (x - 1) (y - 1) ≥ (d - 1) * (d - 2) + (d ^ 2 * (2 * d - 3) / 2) * (2 / d - 1 / x - 1 / y)`
for all `d ≥ 2` and positive integers `x, y`, summing over all `2 * |E| ≥ n * d` oriented edges
gives at least `n * d * (d - 1) * (d - 2)` labelled copies.
-/

namespace Arxiv260908012P4

open OMA.S_arxiv_2609_08012

private lemma nonstar_t3_is_path
    (tree : Finset (Finset (Fin (3 + 2 - 1))))
    (htree : IsTightTree 2 3 tree)
    (hnonstar : ¬ ∃ c : Fin (3 + 2 - 1), ∀ e ∈ tree, c ∈ e) :
    ∃ v₀ v₁ v₂ v₃ : Fin (3 + 2 - 1),
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      tree = {{v₀, v₁}, {v₁, v₂}, {v₂, v₃}} := by
  rcases htree with ⟨hunif, _, order, hmap, hattach⟩
  let i₀ : Fin 3 := ⟨0, by decide⟩
  let i₁ : Fin 3 := ⟨1, by decide⟩
  let i₂ : Fin 3 := ⟨2, by decide⟩
  let e₀ := order i₀
  let e₁ := order i₁
  let e₂ := order i₂
  have htree_eq : tree = {e₀, e₁, e₂} := by
    rw [← hmap]
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i₁, rfl⟩
      · exact ⟨i₂, rfl⟩
  have he₀_mem : e₀ ∈ tree := by rw [htree_eq]; simp
  have he₁_mem : e₁ ∈ tree := by rw [htree_eq]; simp
  have he₂_mem : e₂ ∈ tree := by rw [htree_eq]; simp
  have he₀_card : e₀.card = 2 := hunif e₀ he₀_mem
  have he₁_card : e₁.card = 2 := hunif e₁ he₁_mem
  have he₂_card : e₂.card = 2 := hunif e₂ he₂_mem
  obtain ⟨c, hc_mem, p₁, hp₁_lt, hc_fresh, hc_sub⟩ := hattach i₁ (by decide)
  have hp₁_eq : p₁ = i₀ := by
    ext
    change p₁.val = 0
    have : p₁.val < 1 := hp₁_lt
    omega
  rw [hp₁_eq] at hc_sub
  have hc_not₀ : c ∉ e₀ := hc_fresh i₀ (by decide)
  have he₁_er_card : (e₁.erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc_mem, he₁_card]
  obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < (e₁.erase c).card)
  have hbc : b ≠ c := Finset.ne_of_mem_erase hb_er
  have hb₁ : b ∈ e₁ := Finset.mem_of_mem_erase hb_er
  have hb₀ : b ∈ e₀ := hc_sub hb_er
  have he₁_eq : e₁ = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset_iff.mpr ⟨hb₁, Finset.singleton_subset_iff.mpr hc_mem⟩
    · rw [Finset.card_pair hbc, he₁_card]
  have he₀_er_card : (e₀.erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb₀, he₀_card]
  obtain ⟨a, ha_er⟩ := Finset.card_pos.mp (by omega : 0 < (e₀.erase b).card)
  have hab : a ≠ b := Finset.ne_of_mem_erase ha_er
  have ha₀ : a ∈ e₀ := Finset.mem_of_mem_erase ha_er
  have hac : a ≠ c := fun h => hc_not₀ (h ▸ ha₀)
  have he₀_eq : e₀ = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset_iff.mpr ⟨ha₀, Finset.singleton_subset_iff.mpr hb₀⟩
    · rw [Finset.card_pair hab, he₀_card]
  obtain ⟨w, hw_mem, p₂, hp₂_lt, hw_fresh, hw_sub⟩ := hattach i₂ (by decide)
  have hw_not₀ : w ∉ e₀ := hw_fresh i₀ (by decide)
  have hw_not₁ : w ∉ e₁ := hw_fresh i₁ (by decide)
  have hwa : w ≠ a := fun h => hw_not₀ (h ▸ ha₀)
  have hwb : w ≠ b := fun h => hw_not₀ (h ▸ hb₀)
  have hwc : w ≠ c := fun h => hw_not₁ (h ▸ hc_mem)
  have he₂_er_card : (e₂.erase w).card = 1 := by
    rw [Finset.card_erase_of_mem hw_mem, he₂_card]
  obtain ⟨u, hu_er⟩ := Finset.card_pos.mp (by omega : 0 < (e₂.erase w).card)
  have huw : u ≠ w := Finset.ne_of_mem_erase hu_er
  have hu₂ : u ∈ e₂ := Finset.mem_of_mem_erase hu_er
  have hup₂ : u ∈ order p₂ := hw_sub hu_er
  have he₂_eq : e₂ = {u, w} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset_iff.mpr ⟨hu₂, Finset.singleton_subset_iff.mpr hw_mem⟩
    · rw [Finset.card_pair huw, he₂_card]
  have hu_cases : u = a ∨ u = b ∨ u = c := by
    have hp₂_cases : p₂ = i₀ ∨ p₂ = i₁ := by
      have hlt : p₂.val < 2 := hp₂_lt
      fin_cases p₂
      · left; rfl
      · right; rfl
      · exact absurd hlt (by decide)
    rcases hp₂_cases with rfl | rfl
    · change u ∈ e₀ at hup₂
      rw [he₀_eq] at hup₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hup₂
      tauto
    · change u ∈ e₁ at hup₂
      rw [he₁_eq] at hup₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hup₂
      tauto
  rcases hu_cases with hu_eq | hu_eq | hu_eq
  · rw [hu_eq] at he₂_eq
    refine ⟨w, a, b, c, hwa, hwb, hwc, hab, hac, hbc, ?_⟩
    rw [htree_eq, he₀_eq, he₁_eq, he₂_eq, Finset.pair_comm a w]
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exfalso
    rw [hu_eq] at hu₂
    apply hnonstar
    refine ⟨b, fun e he => ?_⟩
    rw [htree_eq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hb₀
    · exact hb₁
    · exact hu₂
  · rw [hu_eq] at he₂_eq
    refine ⟨a, b, c, w, hab, hac, hwa.symm, hbc, hwb.symm, hwc.symm, ?_⟩
    rw [htree_eq, he₀_eq, he₁_eq, he₂_eq]

private lemma labelledCopies_path_ge {n : ℕ}
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host)
    (tree : Finset (Finset (Fin (3 + 2 - 1))))
    (v₀ v₁ v₂ v₃ : Fin (3 + 2 - 1))
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (htree_eq : tree = {{v₀, v₁}, {v₁, v₂}, {v₂, v₃}}) :
    (∑ bc ∈ Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host),
      ((((Finset.univ.filter (fun w : Fin n => ({bc.1, w} : Finset (Fin n)) ∈ host)).card : ℝ) - 1) *
       (((Finset.univ.filter (fun w : Fin n => ({bc.2, w} : Finset (Fin n)) ∈ host)).card : ℝ) - 1) -
       min (((Finset.univ.filter (fun w : Fin n => ({bc.1, w} : Finset (Fin n)) ∈ host)).card : ℝ) - 1)
           (((Finset.univ.filter (fun w : Fin n => ({bc.2, w} : Finset (Fin n)) ∈ host)).card : ℝ) - 1))) ≤
      (labelledCopies tree host : ℝ) := by
  classical
  have hall_v : ∀ x : Fin (3 + 2 - 1), x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ := by
    have hcard4 : ({v₀, v₁, v₂, v₃} : Finset (Fin (3 + 2 - 1))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
      · simp [h01, h02, h03]
    have huniv : ({v₀, v₁, v₂, v₃} : Finset (Fin (3 + 2 - 1))) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard4)
    intro x
    have hx : x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin (3 + 2 - 1))) := by
      rw [huniv]
      exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have hno_loop : ∀ v : Fin n, ({v, v} : Finset (Fin n)) ∉ host := by
    intro v hvv
    have h2 : ({v, v} : Finset (Fin n)).card = 2 := hhost _ hvv
    have h1 : ({v, v} : Finset (Fin n)).card = 1 := by simp
    omega
  let N : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host)
  let S : Finset (Fin (3 + 2 - 1) ↪ Fin n) :=
    Finset.univ.filter (fun f : Fin (3 + 2 - 1) ↪ Fin n => ∀ e ∈ tree, e.map f ∈ host)
  have hlab : labelledCopies tree host = S.card := by
    unfold labelledCopies
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hlab]
  have hmaps : ∀ f ∈ S, (f v₁, f v₂) ∈ P := by
    intro f hf
    have hmem : ({v₁, v₂} : Finset (Fin (3 + 2 - 1))) ∈ tree := by rw [htree_eq]; simp
    have hmap_in := (Finset.mem_filter.mp hf).2 _ hmem
    have hpair : ({v₁, v₂} : Finset (Fin (3 + 2 - 1))).map f = {f v₁, f v₂} := by simp
    rw [hpair] at hmap_in
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_in⟩
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun f : Fin (3 + 2 - 1) ↪ Fin n => (f v₁, f v₂)) (s := S) (t := P) hmaps
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_le_sum fun bc hbc => ?_
  rcases bc with ⟨b, c⟩
  have hbc_edge : ({b, c} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp hbc).2
  have hbc_ne : b ≠ c := fun h => hno_loop b (h ▸ hbc_edge)
  have hc_in_Nb : c ∈ N b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc_edge⟩
  have hb_in_Nc : b ∈ N c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Finset.pair_comm] using hbc_edge⟩
  let U : Finset (Fin n × Fin n) := ((N b).erase c) ×ˢ ((N c).erase b)
  let F : Finset (Fin n × Fin n) := U.filter (fun aw => aw.1 ≠ aw.2)
  let D : Finset (Fin n × Fin n) := U.filter (fun aw => aw.1 = aw.2)
  have hF_le : F.card ≤ (S.filter (fun f => (f v₁, f v₂) = (b, c))).card := by
    let mkFn : Fin n × Fin n → Fin (3 + 2 - 1) → Fin n :=
      fun aw x => if x = v₀ then aw.1 else if x = v₁ then b else if x = v₂ then c else aw.2
    have hmk_v0 : ∀ aw, mkFn aw v₀ = aw.1 := fun aw => by simp [mkFn]
    have hmk_v1 : ∀ aw, mkFn aw v₁ = b := fun aw => by simp [mkFn, h01.symm]
    have hmk_v2 : ∀ aw, mkFn aw v₂ = c := fun aw => by simp [mkFn, h02.symm, h12.symm]
    have hmk_v3 : ∀ aw, mkFn aw v₃ = aw.2 := fun aw => by simp [mkFn, h03.symm, h13.symm, h23.symm]
    have hmk_inj : ∀ aw ∈ F, Function.Injective (mkFn aw) := by
      intro aw haw
      rcases aw with ⟨a, w⟩
      have haw_ne : a ≠ w := (Finset.mem_filter.mp haw).2
      have haw_U : (a, w) ∈ U := (Finset.mem_filter.mp haw).1
      rcases Finset.mem_product.mp haw_U with ⟨ha_er, hw_er⟩
      have hac : a ≠ c := Finset.ne_of_mem_erase ha_er
      have hab_edge : ({b, a} : Finset (Fin n)) ∈ host :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha_er)).2
      have hab : a ≠ b := fun h => hno_loop b (h ▸ hab_edge)
      have hwb : w ≠ b := Finset.ne_of_mem_erase hw_er
      have hcw_edge : ({c, w} : Finset (Fin n)) ∈ host :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw_er)).2
      have hwc : w ≠ c := fun h => hno_loop c (h ▸ hcw_edge)
      intro x y hxy
      rcases hall_v x with rfl | rfl | rfl | rfl <;>
        rcases hall_v y with rfl | rfl | rfl | rfl <;>
        simp only [hmk_v0, hmk_v1, hmk_v2, hmk_v3] at hxy
      all_goals first | rfl | exact (hab hxy).elim | exact (hab hxy.symm).elim |
        exact (hac hxy).elim | exact (hac hxy.symm).elim |
        exact (haw_ne hxy).elim | exact (haw_ne hxy.symm).elim |
        exact (hbc_ne hxy).elim | exact (hbc_ne hxy.symm).elim |
        exact (hwb hxy.symm).elim | exact (hwb hxy).elim |
        exact (hwc hxy.symm).elim | exact (hwc hxy).elim
    by_cases hFne : F.Nonempty
    · obtain ⟨aw₀, haw₀⟩ := hFne
      refine Finset.card_le_card_of_injOn
        (fun aw => if h : aw ∈ F then ⟨mkFn aw, hmk_inj aw h⟩ else ⟨mkFn aw₀, hmk_inj aw₀ haw₀⟩)
        ?_ ?_
      · intro aw haw
        have haw' : aw ∈ F := Finset.mem_coe.mp haw
        dsimp only
        rw [dif_pos haw']
        rcases aw with ⟨a, w⟩
        have haw_U : (a, w) ∈ U := (Finset.mem_filter.mp haw').1
        rcases Finset.mem_product.mp haw_U with ⟨ha_er, hw_er⟩
        have hab_edge : ({a, b} : Finset (Fin n)) ∈ host := by
          simpa [Finset.pair_comm] using (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha_er)).2
        have hcw_edge : ({c, w} : Finset (Fin n)) ∈ host :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw_er)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
        · intro e he
          rw [htree_eq] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · simpa [hmk_v0, hmk_v1] using hab_edge
          · simpa [hmk_v1, hmk_v2] using hbc_edge
          · simpa [hmk_v2, hmk_v3] using hcw_edge
        · exact Prod.ext (hmk_v1 (a, w)) (hmk_v2 (a, w))
      · intro aw₁ haw₁ aw₂ haw₂ heq
        dsimp only at heq
        rw [dif_pos (Finset.mem_coe.mp haw₁), dif_pos (Finset.mem_coe.mp haw₂)] at heq
        have h0 : mkFn aw₁ v₀ = mkFn aw₂ v₀ := congrFun (congrArg DFunLike.coe heq) v₀
        have h3 : mkFn aw₁ v₃ = mkFn aw₂ v₃ := congrFun (congrArg DFunLike.coe heq) v₃
        rw [hmk_v0, hmk_v0] at h0
        rw [hmk_v3, hmk_v3] at h3
        exact Prod.ext h0 h3
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]
      exact Nat.zero_le _
  have hU_split : F.card + D.card = U.card := by
    have hdisj : Disjoint F D := by
      rw [Finset.disjoint_left]
      intro aw hF hD
      exact (Finset.mem_filter.mp hF).2 (Finset.mem_filter.mp hD).2
    have hunion : F ∪ D = U := by
      ext aw
      simp only [F, D, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hU_card : U.card = ((N b).card - 1) * ((N c).card - 1) := by
    rw [Finset.card_product, Finset.card_erase_of_mem hc_in_Nb, Finset.card_erase_of_mem hb_in_Nc]
  have hD_le_b : D.card ≤ (N b).card - 1 := by
    rw [← Finset.card_erase_of_mem hc_in_Nb]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq hpq
      have hp_eq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      have hq_eq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
      exact Prod.ext hpq (by rw [← hp_eq, ← hq_eq, hpq])
  have hD_le_c : D.card ≤ (N c).card - 1 := by
    rw [← Finset.card_erase_of_mem hb_in_Nc]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp q hq hpq
      have hp_eq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      have hq_eq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
      exact Prod.ext (by rw [hp_eq, hq_eq, hpq]) hpq
  have hNb_pos : 1 ≤ (N b).card := Finset.card_pos.mpr ⟨c, hc_in_Nb⟩
  have hNc_pos : 1 ≤ (N c).card := Finset.card_pos.mpr ⟨b, hb_in_Nc⟩
  have hD_le_min : (D.card : ℝ) ≤ min (((N b).card : ℝ) - 1) (((N c).card : ℝ) - 1) := by
    refine le_min ?_ ?_
    · have h : (D.card : ℝ) ≤ (((N b).card - 1 : ℕ) : ℝ) := by exact_mod_cast hD_le_b
      rwa [Nat.cast_sub hNb_pos, Nat.cast_one] at h
    · have h : (D.card : ℝ) ≤ (((N c).card - 1 : ℕ) : ℝ) := by exact_mod_cast hD_le_c
      rwa [Nat.cast_sub hNc_pos, Nat.cast_one] at h
  have hU_real : (U.card : ℝ) = (((N b).card : ℝ) - 1) * (((N c).card : ℝ) - 1) := by
    rw [hU_card, Nat.cast_mul, Nat.cast_sub hNb_pos, Nat.cast_sub hNc_pos, Nat.cast_one]
  have hsplit_real : (F.card : ℝ) + (D.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hU_split
  have hF_real : (F.card : ℝ) ≤ ((S.filter (fun f => (f v₁, f v₂) = (b, c))).card : ℝ) := by
    exact_mod_cast hF_le
  linarith

private lemma edge_term_ge_of_le {d : ℝ} (hd : 2 ≤ d) {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (d - 1) * (d - 2) + d ^ 2 * (2 * d - 3) / 2 * (2 / d - 1 / (x : ℝ) - 1 / (y : ℝ)) ≤
      ((x : ℝ) - 1) * ((y : ℝ) - 1) - min ((x : ℝ) - 1) ((y : ℝ) - 1) := by
  let X : ℝ := (x : ℝ)
  let Y : ℝ := (y : ℝ)
  have hX1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hx
  have hXY : X ≤ Y := by dsimp only [X, Y]; exact_mod_cast hxy
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hd_pos : 0 < d := by linarith
  have hmin : min (X - 1) (Y - 1) = X - 1 := min_eq_left (by linarith)
  change (d - 1) * (d - 2) + d ^ 2 * (2 * d - 3) / 2 * (2 / d - 1 / X - 1 / Y) ≤
    (X - 1) * (Y - 1) - min (X - 1) (Y - 1)
  rw [hmin]
  let A : ℝ := 2 * X * (X - 1)
  let B : ℝ := -4 * X ^ 2 - 6 * d * (d - 2) * X + d ^ 2 * (2 * d - 3)
  let C : ℝ := d ^ 2 * (2 * d - 3) * X
  have hdiff_id :
      2 * X * Y * (((X - 1) * (Y - 1) - (X - 1)) -
        ((d - 1) * (d - 2) + d ^ 2 * (2 * d - 3) / 2 * (2 / d - 1 / X - 1 / Y))) =
        A * Y ^ 2 + B * Y + C := by
    dsimp only [A, B, C]
    field_simp [ne_of_gt hX_pos, ne_of_gt hY_pos, ne_of_gt hd_pos]
    ring
  have hQ_nonneg : 0 ≤ A * Y ^ 2 + B * Y + C := by
    by_cases hx1 : x = 1
    · have hX_eq : X = 1 := by simp [X, hx1]
      have hQ1 : A * Y ^ 2 + B * Y + C =
          (d - 2) ^ 2 * (2 * d - 1) * Y + d ^ 2 * (2 * d - 3) := by
        dsimp only [A, B, C]
        rw [hX_eq]
        ring
      rw [hQ1]
      have h2d1 : 0 ≤ 2 * d - 1 := by linarith
      have h2d3 : 0 ≤ 2 * d - 3 := by linarith
      positivity
    · have hX2 : (2 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast (show 2 ≤ x by omega)
      have hA_pos : 0 < A := by
        dsimp only [A]
        nlinarith
      let S : ℝ := 2 * A * X + B
      let D : ℝ := 4 * A * C - B ^ 2
      have hQ_from_S : 0 ≤ S → 0 ≤ A * Y ^ 2 + B * Y + C := by
        intro hS
        have hid : A * Y ^ 2 + B * Y + C =
            A * (Y - X) ^ 2 + S * (Y - X) + 2 * X * (X - d) ^ 2 * (X + 2 * d - 3) := by
          dsimp only [A, B, C, S]
          ring
        rw [hid]
        have hYX : 0 ≤ Y - X := by linarith
        have hX2d3 : 0 ≤ X + 2 * d - 3 := by linarith
        have hA_nn : 0 ≤ A := le_of_lt hA_pos
        positivity
      have hQ_from_D : 0 ≤ D → 0 ≤ A * Y ^ 2 + B * Y + C := by
        intro hD
        have hid : 4 * A * (A * Y ^ 2 + B * Y + C) = (2 * A * Y + B) ^ 2 + D := by
          dsimp only [D]
          ring
        have h4AQ : 0 ≤ 4 * A * (A * Y ^ 2 + B * Y + C) := by
          rw [hid]
          positivity
        nlinarith
      by_cases hR1 : 3 * X ≤ d
      · apply hQ_from_S
        let b : ℝ := X - 2
        let a : ℝ := d - 3 * X
        have hb : 0 ≤ b := by linarith
        have ha : 0 ≤ a := by linarith
        have hS_eq : S = 36 + 52 * b + 25 * b ^ 2 + 4 * b ^ 3 +
            60 * a + 66 * a * b + 18 * a * b ^ 2 + 21 * a ^ 2 + 12 * a ^ 2 * b + 2 * a ^ 3 := by
          dsimp only [S, A, B, a, b]
          ring
        rw [hS_eq]
        positivity
      · by_cases hR3 : d - (1 : ℝ) / 6 ≤ X
        · apply hQ_from_S
          let a : ℝ := d - 2
          let b : ℝ := X - (d - (1 : ℝ) / 6)
          have ha : 0 ≤ a := by dsimp only [a]; linarith
          have hb : 0 ≤ b := by dsimp only [b]; linarith
          have hS_eq : S = (95 : ℝ) / 54 + 11 * b + 14 * b ^ 2 + 4 * b ^ 3 +
              a + 16 * a * b + 12 * a * b ^ 2 + 6 * a ^ 2 * b := by
            dsimp only [S, A, B, a, b]
            ring
          rw [hS_eq]
          positivity
        · apply hQ_from_D
          let u : ℝ := X - 2
          let v : ℝ := d - (1 : ℝ) / 6 - X
          let w : ℝ := 3 * X - d
          have hu : 0 ≤ u := by dsimp only [u]; linarith
          have hv : 0 ≤ v := by dsimp only [v]; linarith
          have hw : 0 ≤ w := by dsimp only [w]; linarith
          have hD_eq : D = 4 * v ^ 4 * w * (2 * u + (11 : ℝ) / 6 + v) +
              ((1616 : ℝ) / 729 + (10052 : ℝ) / 81 * v + (10693 : ℝ) / 108 * v ^ 2 +
               (1862 : ℝ) / 27 * v ^ 3 + (173 : ℝ) / 9 * v ^ 4 + (40 : ℝ) / 3 * u +
               (925 : ℝ) / 3 * u * v + 246 * u * v ^ 2 + 180 * u * v ^ 3 +
               (80 : ℝ) / 3 * u * v ^ 4 + (461 : ℝ) / 27 * u ^ 2 + (2524 : ℝ) / 9 * u ^ 2 * v +
               226 * u ^ 2 * v ^ 2 + 136 * u ^ 2 * v ^ 3 + 8 * u ^ 2 * v ^ 4 +
               (220 : ℝ) / 27 * u ^ 3 + (332 : ℝ) / 3 * u ^ 3 * v + 88 * u ^ 3 * v ^ 2 +
               32 * u ^ 3 * v ^ 3 + (4 : ℝ) / 3 * u ^ 4 + 16 * u ^ 4 * v + 12 * u ^ 4 * v ^ 2) := by
            dsimp only [D, A, B, C, u, v, w]
            ring
          rw [hD_eq]
          positivity
  have h2XY_pos : 0 < 2 * X * Y := by positivity
  have hdiff_nn :
      0 ≤ ((X - 1) * (Y - 1) - (X - 1)) -
        ((d - 1) * (d - 2) + d ^ 2 * (2 * d - 3) / 2 * (2 / d - 1 / X - 1 / Y)) := by
    nlinarith [hdiff_id, hQ_nonneg, h2XY_pos]
  linarith

private lemma edge_term_ge {d : ℝ} (hd : 2 ≤ d) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (d - 1) * (d - 2) + d ^ 2 * (2 * d - 3) / 2 * (2 / d - 1 / (x : ℝ) - 1 / (y : ℝ)) ≤
      ((x : ℝ) - 1) * ((y : ℝ) - 1) - min ((x : ℝ) - 1) ((y : ℝ) - 1) := by
  rcases le_total x y with hxy | hyx
  · exact edge_term_ge_of_le hd hx hxy
  · have h := edge_term_ge_of_le hd hy hyx
    have h1 : 2 / d - 1 / (y : ℝ) - 1 / (x : ℝ) = 2 / d - 1 / (x : ℝ) - 1 / (y : ℝ) := by ring
    have h2 : ((y : ℝ) - 1) * ((x : ℝ) - 1) - min ((y : ℝ) - 1) ((x : ℝ) - 1) =
        ((x : ℝ) - 1) * ((y : ℝ) - 1) - min ((x : ℝ) - 1) ((y : ℝ) - 1) := by
      rw [mul_comm, min_comm]
    rw [h1, h2] at h
    exact h

private lemma card_orientedEdges {n : ℕ}
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host) :
    (Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host)).card =
      2 * host.card := by
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host)
  have hp := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n))) (s := P) (t := host)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  change P.card = 2 * host.card
  rw [hp]
  have hfib : ∀ e ∈ host,
      (P.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) = e)).card = 2 := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hhost e he)
    have hset : P.filter (fun p : Fin n × Fin n =>
        ({p.1, p.2} : Finset (Fin n)) = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hpair⟩
        have hx : x = a ∨ x = b := by
          have : x ∈ ({a, b} : Finset (Fin n)) := by rw [← hpair]; simp
          simpa using this
        have hy : y = a ∨ y = b := by
          have : y ∈ ({a, b} : Finset (Fin n)) := by rw [← hpair]; simp
          simpa using this
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exfalso
          rw [hx, hy] at hpair
          have h1 : ({a, a} : Finset (Fin n)).card = 1 := by simp
          have h2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
          rw [hpair] at h1
          omega
        · left; exact ⟨hx, hy⟩
        · right; exact ⟨hx, hy⟩
        · exfalso
          rw [hx, hy] at hpair
          have h1 : ({b, b} : Finset (Fin n)).card = 1 := by simp
          have h2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
          rw [hpair] at h1
          omega
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]
          exact ⟨he, rfl⟩
        · rw [hx, hy]
          exact ⟨by simpa [Finset.pair_comm] using he, Finset.pair_comm b a⟩
    rw [hset, Finset.card_pair (fun h => hab (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_inv_deg_fst_le {n : ℕ} (host : Finset (Finset (Fin n))) :
    (∑ bc ∈ Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host),
      (1 : ℝ) / ((Finset.univ.filter (fun w : Fin n => ({bc.1, w} : Finset (Fin n)) ∈ host)).card : ℝ)) ≤
      (n : ℝ) := by
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host)
  let N : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := P) (t := Finset.univ) (g := Prod.fst)
    (f := fun bc : Fin n × Fin n => (1 : ℝ) / ((N bc.1).card : ℝ))
    (fun _ _ => Finset.mem_univ _)
  change (∑ bc ∈ P, (1 : ℝ) / ((N bc.1).card : ℝ)) ≤ (n : ℝ)
  rw [← hfib]
  have hle : ∑ b : Fin n, ∑ bc ∈ P.filter (fun p => p.1 = b), (1 : ℝ) / ((N bc.1).card : ℝ) ≤
      ∑ _b : Fin n, (1 : ℝ) := by
    refine Finset.sum_le_sum fun b _ => ?_
    have hconst : ∑ bc ∈ P.filter (fun p => p.1 = b), (1 : ℝ) / ((N bc.1).card : ℝ) =
        ∑ _bc ∈ P.filter (fun p => p.1 = b), (1 : ℝ) / ((N b).card : ℝ) := by
      refine Finset.sum_congr rfl fun bc hbc => ?_
      rw [(Finset.mem_filter.mp hbc).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (P.filter (fun p => p.1 = b)).card = (N b).card := by
      refine Finset.card_bij' (fun p _ => p.2) (fun w _ => (b, w)) ?_ ?_ ?_ ?_
      · rintro ⟨b', w⟩ hp
        simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨he, rfl⟩
        exact he
      · intro w hw
        simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨hw, trivial⟩
      · rintro ⟨b', w⟩ hp
        simp only [Finset.mem_filter] at hp
        exact Prod.ext hp.2.symm rfl
      · intro w _
        rfl
    rw [hcard_eq]
    by_cases h0 : (N b).card = 0
    · simp [h0]
    · have hne : ((N b).card : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [mul_one_div_cancel hne]
  have hsum1 : (∑ _b : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  linarith

private lemma sum_inv_deg_snd_le {n : ℕ} (host : Finset (Finset (Fin n))) :
    (∑ bc ∈ Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host),
      (1 : ℝ) / ((Finset.univ.filter (fun w : Fin n => ({bc.2, w} : Finset (Fin n)) ∈ host)).card : ℝ)) ≤
      (n : ℝ) := by
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host)
  let N : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)
  have hswap : (∑ bc ∈ P, (1 : ℝ) / ((N bc.2).card : ℝ)) =
      ∑ bc ∈ P, (1 : ℝ) / ((N bc.1).card : ℝ) := by
    refine Finset.sum_bij (fun bc _ => (bc.2, bc.1)) ?_ ?_ ?_ ?_
    · intro bc hbc
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hbc ⊢
      simpa [Finset.pair_comm] using hbc
    · intro bc₁ _ bc₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext h2 h1
    · intro bc hbc
      refine ⟨(bc.2, bc.1), ?_, Prod.ext rfl rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hbc ⊢
      simpa [Finset.pair_comm] using hbc
    · intro bc _
      rfl
  change (∑ bc ∈ P, (1 : ℝ) / ((N bc.2).card : ℝ)) ≤ (n : ℝ)
  rw [hswap]
  exact sum_inv_deg_fst_le host

end Arxiv260908012P4

theorem OMA.solution : OMA.R_arxiv_2609_08012_R1_H1_R1.H1 := by
  intro n _ d hd host hhost hcard tree htree hnonstar
  open OMA.S_arxiv_2609_08012 in
  have hd2 : (2 : ℝ) ≤ d := by
    simpa using hd
  obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, htree_eq⟩ :=
    Arxiv260908012P4.nonstar_t3_is_path tree htree hnonstar
  have hpath := Arxiv260908012P4.labelledCopies_path_ge host hhost tree
    v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 htree_eq
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host)
  let N : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)
  let β : ℝ := d ^ 2 * (2 * d - 3) / 2
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]
    have : 0 ≤ 2 * d - 3 := by linarith
    positivity
  have hpointwise :
      ∑ bc ∈ P, ((d - 1) * (d - 2) + β * (2 / d - 1 / ((N bc.1).card : ℝ) - 1 / ((N bc.2).card : ℝ))) ≤
        ∑ bc ∈ P,
          ((((N bc.1).card : ℝ) - 1) * (((N bc.2).card : ℝ) - 1) -
            min (((N bc.1).card : ℝ) - 1) (((N bc.2).card : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun bc hbc => ?_
    have hbc_edge : ({bc.1, bc.2} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp hbc).2
    have hx : 1 ≤ (N bc.1).card :=
      Finset.card_pos.mpr ⟨bc.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc_edge⟩⟩
    have hy : 1 ≤ (N bc.2).card :=
      Finset.card_pos.mpr ⟨bc.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [Finset.pair_comm] using hbc_edge⟩⟩
    exact Arxiv260908012P4.edge_term_ge hd2 hx hy
  have hsum_expand :
      ∑ bc ∈ P, ((d - 1) * (d - 2) + β * (2 / d - 1 / ((N bc.1).card : ℝ) - 1 / ((N bc.2).card : ℝ))) =
        (P.card : ℝ) * ((d - 1) * (d - 2) + β * (2 / d)) -
          β * (∑ bc ∈ P, (1 : ℝ) / ((N bc.1).card : ℝ)) -
          β * (∑ bc ∈ P, (1 : ℝ) / ((N bc.2).card : ℝ)) := by
    have hsplit : ∀ bc ∈ P,
        (d - 1) * (d - 2) + β * (2 / d - 1 / ((N bc.1).card : ℝ) - 1 / ((N bc.2).card : ℝ)) =
          ((d - 1) * (d - 2) + β * (2 / d)) -
            β * ((1 : ℝ) / ((N bc.1).card : ℝ)) -
            β * ((1 : ℝ) / ((N bc.2).card : ℝ)) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hP_card : (P.card : ℝ) = 2 * (host.card : ℝ) := by
    exact_mod_cast Arxiv260908012P4.card_orientedEdges host hhost
  have hn_choose : (n.choose 1 : ℝ) = (n : ℝ) := by rw [Nat.choose_one_right]
  have hnd_le_P : (n : ℝ) * d ≤ (P.card : ℝ) := by
    rw [hn_choose] at hcard
    linarith
  have hcoeff_nn : 0 ≤ (d - 1) * (d - 2) + β * (2 / d) := by
    have hd_pos : 0 < d := by linarith
    have h1 : 0 ≤ (d - 1) * (d - 2) := by nlinarith
    have h2 : 0 ≤ β * (2 / d) := by positivity
    linarith
  have hmul_P :
      (n : ℝ) * d * ((d - 1) * (d - 2) + β * (2 / d)) ≤
        (P.card : ℝ) * ((d - 1) * (d - 2) + β * (2 / d)) :=
    mul_le_mul_of_nonneg_right hnd_le_P hcoeff_nn
  have hinv1 := Arxiv260908012P4.sum_inv_deg_fst_le host
  have hinv2 := Arxiv260908012P4.sum_inv_deg_snd_le host
  have hβ_inv1 : β * (∑ bc ∈ P, (1 : ℝ) / ((N bc.1).card : ℝ)) ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hinv1 hβ_nn
  have hβ_inv2 : β * (∑ bc ∈ P, (1 : ℝ) / ((N bc.2).card : ℝ)) ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hinv2 hβ_nn
  have hff : OMA.S_arxiv_2609_08012.fallingFactorial d 3 = d * (d - 1) * (d - 2) := by
    unfold OMA.S_arxiv_2609_08012.fallingFactorial
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    ring
  have hlhs_simp :
      ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) * OMA.S_arxiv_2609_08012.fallingFactorial d 3 =
        (n : ℝ) * d * ((d - 1) * (d - 2) + β * (2 / d)) - β * (n : ℝ) - β * (n : ℝ) := by
    rw [Nat.factorial_one, Nat.cast_one, one_mul, hn_choose, hff]
    have hd_ne : d ≠ 0 := by linarith
    field_simp [hd_ne]
    ring
  rw [hlhs_simp]
  change _ ≤ (OMA.S_arxiv_2609_08012.labelledCopies tree host : ℝ)
  linarith [hpath, hpointwise, hsum_expand, hmul_P, hβ_inv1, hβ_inv2]
