import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1
import Mathlib

/-!
# Three-quarters degree coloring and global bare-edge matchings

Reduction of `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.H2`.

Using Brooks theorem for subcubic `K4`-free graphs (`H1`), we prove inside `main`:
1. A weighted Lovasz degree-decomposition lemma (with weights `12 / c_i` for capacities
   in `{1, 2, 3, 4}`), partitioning any `K4`-free graph of maximum degree `< m` into
   `m / 4` subcubic `K4`-free parts plus at most one remainder part of maximum degree
   `< m % 4`, which yields unconditional colorability `G.Colorable (H n - H n / 4)`.
   In particular, when `H n = 10`, `G.Colorable 8` holds unconditionally and discharges
   the conditional bound `28 <= b`.
2. From the bipartite Hall bare-edge matching hypothesis, any proper `q`-coloring of a
   counterexample yields a global vertex-disjoint bare-edge matching `M` satisfying
   `n <= ((q + 1) / 2) * (H n - 1) + M.card`.

Instantiating both the bare-edge density inequality and the global bare-edge matching
at `q0 = H n - H n / 4` produces the strengthened residual step `H2`.
-/

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.H2
-- Credit: @hkalodner

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1

private lemma indep_card_lt {n : ℕ} (G : SimpleGraph (Fin n))
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (I : Finset (Fin n)) (hI : G.IsIndepSet (I : Set (Fin n))) :
    I.card < Erdos151.H n := by
  by_contra! hle
  apply hfail
  have hcov : G.IsCliqueTransversal Iᶜ := by
    intro K hK
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hK.2
    have hadj : G.Adj x y := hK.1.prop hx hy hxy
    by_cases hxI : x ∈ I
    · refine ⟨y, hy, mem_compl.mpr fun hyI => hI hxI hyI hxy hadj⟩
    · exact ⟨x, hx, mem_compl.mpr hxI⟩
  have hτ : G.cliqueTransversalNumber ≤ (Iᶜ).card := Nat.sInf_le ⟨Iᶜ, hcov, rfl⟩
  rw [card_compl, Fintype.card_fin] at hτ
  exact hτ.trans (Nat.sub_le_sub_left hle n)

private lemma greedy_colorable : ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (univ.filter (G.Adj v)).card < d) → G.Colorable d := by
  intro n
  induction n with
  | zero =>
    intro d G _
    exact ⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩⟩
  | succ n ih =>
    intro d G hdeg
    let G' : SimpleGraph (Fin n) := G.comap Fin.castSucc
    have hdeg' : ∀ u : Fin n, (univ.filter (G'.Adj u)).card < d := by
      intro u
      have hle : (univ.filter (G'.Adj u)).card ≤ (univ.filter (G.Adj u.castSucc)).card := by
        have hsub : (univ.filter (G'.Adj u)).image Fin.castSucc ⊆ univ.filter (G.Adj u.castSucc) := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
        calc (univ.filter (G'.Adj u)).card
            = ((univ.filter (G'.Adj u)).image Fin.castSucc).card :=
              (card_image_of_injective _ (Fin.castSucc_injective n)).symm
          _ ≤ (univ.filter (G.Adj u.castSucc)).card := card_le_card hsub
      exact lt_of_le_of_lt hle (hdeg u.castSucc)
    obtain ⟨c'⟩ := ih d G' hdeg'
    let nb : Finset (Fin n) := univ.filter (fun u : Fin n => G.Adj (Fin.last n) u.castSucc)
    have hnb_card : nb.card < d := by
      have hsub : nb.image Fin.castSucc ⊆ univ.filter (G.Adj (Fin.last n)) := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
      have hle : nb.card ≤ (univ.filter (G.Adj (Fin.last n))).card := by
        calc nb.card = (nb.image Fin.castSucc).card :=
              (card_image_of_injective _ (Fin.castSucc_injective n)).symm
          _ ≤ (univ.filter (G.Adj (Fin.last n))).card := card_le_card hsub
      exact lt_of_le_of_lt hle (hdeg (Fin.last n))
    have hused_lt : (nb.image c').card < (univ : Finset (Fin d)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le hnb_card
    have hne : (univ \ nb.image c').Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hempty
      have hsub : (univ : Finset (Fin d)) ⊆ nb.image c' := sdiff_eq_empty_iff_subset.mp hempty
      exact not_lt_of_ge (card_le_card hsub) hused_lt
    obtain ⟨col, hcol⟩ := hne
    have hcol_not : col ∉ nb.image c' := (mem_sdiff.mp hcol).2
    refine ⟨⟨Fin.lastCases col c', ?_⟩⟩
    intro a b
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last =>
        intro hab
        exact (G.irrefl hab).elim
      | cast b' =>
        intro hab heq
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
        exact hcol_not (mem_image.mpr ⟨b', mem_filter.mpr ⟨mem_univ _, hab⟩, heq.symm⟩)
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        intro hab heq
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
        exact hcol_not (mem_image.mpr ⟨a', mem_filter.mpr ⟨mem_univ _, hab.symm⟩, heq⟩)
      | cast b' =>
        intro hab
        simp only [Fin.lastCases_castSucc]
        exact c'.valid (show G'.Adj a' b' from hab)

private lemma comap_cliqueFree {α β : Type*} {G : SimpleGraph β} {k : ℕ}
    {f : α → β} (hf : Function.Injective f) (hG : G.CliqueFree k) :
    (G.comap f).CliqueFree k := by
  intro s hs
  apply hG (s.image f)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg f h)
    exact hs.1 ha hb hab
  · rw [card_image_of_injective _ hf, hs.2]

private lemma weighted_lovasz_partition {n t : ℕ} (ht : 0 < t) (G : SimpleGraph (Fin n))
    (cap : Fin t → ℕ) (_hcap_pos : ∀ j, 0 < cap j) (hcap_dvd : ∀ j, cap j ∣ 12)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < ∑ j : Fin t, cap j) :
    ∃ p : Fin n → Fin t, ∀ v : Fin n,
      (univ.filter (fun u => G.Adj v u ∧ p u = p v)).card < cap (p v) := by
  let w : Fin t → ℕ := fun j => 12 / cap j
  have hw_mul : ∀ j, cap j * w j = 12 := fun j => Nat.mul_div_cancel' (hcap_dvd j)
  let Φ : (Fin n → Fin t) → ℕ := fun p =>
    ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ p u = p v then w (p u) else 0
  have hne : (univ : Finset (Fin n → Fin t)).Nonempty := ⟨fun _ => ⟨0, ht⟩, mem_univ _⟩
  obtain ⟨p, _, hpmin⟩ := exists_min_image univ Φ hne
  refine ⟨p, ?_⟩
  intro v
  let i : Fin t := p v
  let d : Fin t → ℕ := fun k => (univ.filter (fun u => G.Adj v u ∧ p u = k)).card
  have hstep : ∀ j : Fin t, w i * d i ≤ w j * d j := by
    intro j
    let p' : Fin n → Fin t := Function.update p v j
    let term : (Fin n → Fin t) → Fin n → Fin n → ℕ := fun q u u' =>
      if G.Adj u u' ∧ q u = q u' then w (q u) else 0
    have hdecomp : ∀ q : Fin n → Fin t,
        Φ q = (∑ u ∈ univ.erase v, ∑ u' ∈ univ.erase v, term q u u') +
          (∑ u' ∈ univ.erase v, term q v u') +
          (∑ u ∈ univ.erase v, term q u v) := by
      intro q
      change ∑ u : Fin n, ∑ u' : Fin n, term q u u' = _
      rw [← add_sum_erase _ _ (mem_univ v)]
      have hvv : term q v v = 0 := by simp [term]
      have hrow : ∑ u' : Fin n, term q v u' = ∑ u' ∈ univ.erase v, term q v u' := by
        rw [← add_sum_erase _ _ (mem_univ v), hvv, zero_add]
      have hrest : ∑ u ∈ univ.erase v, ∑ u' : Fin n, term q u u' =
          (∑ u ∈ univ.erase v, term q u v) +
          ∑ u ∈ univ.erase v, ∑ u' ∈ univ.erase v, term q u u' := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← add_sum_erase _ _ (mem_univ v)]
      rw [hrow, hrest]
      omega
    have hsame : ∑ u ∈ univ.erase v, ∑ u' ∈ univ.erase v, term p u u' =
        ∑ u ∈ univ.erase v, ∑ u' ∈ univ.erase v, term p' u u' := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun u' hu' => ?_
      have huv : u ≠ v := (mem_erase.mp hu).1
      have hu'v : u' ≠ v := (mem_erase.mp hu').1
      simp only [term, p', Function.update_of_ne huv, Function.update_of_ne hu'v]
    have hrow_p : ∑ u' ∈ univ.erase v, term p v u' = w i * d i := by
      have h1 : ∑ u' ∈ univ.erase v, term p v u' = ∑ u' : Fin n, term p v u' := by
        rw [← add_sum_erase _ _ (mem_univ v)]
        simp [term]
      rw [h1]
      have h2 : ∑ u' : Fin n, term p v u' =
          ∑ u' ∈ univ.filter (fun u' => G.Adj v u' ∧ p u' = i), w i := by
        rw [sum_filter]
        refine sum_congr rfl fun u' _ => ?_
        simp only [term, i, eq_comm]
      rw [h2, sum_const, smul_eq_mul, mul_comm]
    have hcol_p : ∑ u ∈ univ.erase v, term p u v = w i * d i := by
      have hsym : ∀ u ∈ univ.erase v, term p u v = term p v u := by
        intro u _
        simp only [term, G.adj_comm u v]
        by_cases h : G.Adj v u ∧ p u = p v
        · have heq : p u = p v := h.2
          simp [h.1, heq]
        · have h' : ¬ (G.Adj v u ∧ p v = p u) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
          simp [h, h']
      rw [sum_congr rfl hsym, hrow_p]
    have hrow_p' : ∑ u' ∈ univ.erase v, term p' v u' = w j * d j := by
      have h1 : ∑ u' ∈ univ.erase v, term p' v u' =
          ∑ u' ∈ (univ.erase v).filter (fun u' => G.Adj v u' ∧ p u' = j), w j := by
        rw [sum_filter]
        refine sum_congr rfl fun u' hu' => ?_
        have hu'v : u' ≠ v := (mem_erase.mp hu').1
        simp only [term, p', Function.update_self, Function.update_of_ne hu'v, eq_comm]
      rw [h1, sum_const, smul_eq_mul, mul_comm]
      dsimp only [d]
      congr 2
      ext u'
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · exact fun ⟨_, h⟩ => h
      · exact fun h => ⟨fun heq => G.irrefl (heq ▸ h.1), h⟩
    have hcol_p' : ∑ u ∈ univ.erase v, term p' u v = w j * d j := by
      have hsym : ∀ u ∈ univ.erase v, term p' u v = term p' v u := by
        intro u _
        simp only [term, G.adj_comm u v]
        by_cases h : G.Adj v u ∧ p' u = p' v
        · have heq : p' u = p' v := h.2
          simp [h.1, heq]
        · have h' : ¬ (G.Adj v u ∧ p' v = p' u) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
          simp [h, h']
      rw [sum_congr rfl hsym, hrow_p']
    have hle := hpmin p' (mem_univ p')
    rw [hdecomp p, hdecomp p', hsame, hrow_p, hcol_p, hrow_p', hcol_p'] at hle
    omega
  by_contra! hge
  have hall : ∀ j : Fin t, cap j ≤ d j := by
    intro j
    have h1 : 12 ≤ w i * d i := by
      calc 12 = cap i * w i := (hw_mul i).symm
        _ ≤ d i * w i := Nat.mul_le_mul_right (w i) hge
        _ = w i * d i := Nat.mul_comm _ _
    have h2 : 12 * cap j ≤ 12 * d j := by
      calc 12 * cap j = cap j * 12 := Nat.mul_comm _ _
        _ ≤ cap j * (w i * d i) := Nat.mul_le_mul_left (cap j) h1
        _ ≤ cap j * (w j * d j) := Nat.mul_le_mul_left (cap j) (hstep j)
        _ = (cap j * w j) * d j := (Nat.mul_assoc _ _ _).symm
        _ = 12 * d j := by rw [hw_mul j]
    omega
  have hsum_d : ∑ j : Fin t, d j = (univ.filter (G.Adj v)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ.filter (G.Adj v))
      (t := univ) (fun _ _ => mem_univ _)
    rw [hfib]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [d]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
  have hsum_le : ∑ j : Fin t, cap j ≤ (univ.filter (G.Adj v)).card := by
    rw [← hsum_d]
    exact sum_le_sum fun j _ => hall j
  exact not_lt_of_ge hsum_le (hdeg v)

private lemma colorable_subset_of_comap {n k : ℕ} (hk : 0 < k) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hcol : (G.comap (fun i : Fin S.card =>
      ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).val)).Colorable k) :
    ∃ c : Fin n → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  obtain ⟨c0⟩ := hcol
  refine ⟨fun u => if hu : u ∈ S then c0 (e ⟨u, hu⟩) else ⟨0, hk⟩, ?_⟩
  intro u hu v hv huv
  simp only [hu, hv, ↓reduceDIte]
  apply c0.valid
  show G.Adj (e.symm (e ⟨u, hu⟩)).val (e.symm (e ⟨v, hv⟩)).val
  simpa only [Equiv.symm_apply_apply] using huv

private lemma comap_deg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : S ≃ Fin S.card) (i : Fin S.card)
    [DecidablePred ((G.comap (fun j => (e.symm j).val)).Adj i)]
    [DecidablePred (G.Adj (e.symm i).val)] :
    (univ.filter ((G.comap (fun j => (e.symm j).val)).Adj i)).card =
      (S.filter (G.Adj (e.symm i).val)).card := by
  let f : Fin S.card → Fin n := fun j => (e.symm j).val
  have hfinj : Function.Injective f := fun a b h => e.symm.injective (Subtype.ext h)
  have himg : (univ.filter ((G.comap (fun j => (e.symm j).val)).Adj i)).image f =
      S.filter (G.Adj (e.symm i).val) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(e.symm j).property, hj⟩
    · rintro ⟨hxS, hadj⟩
      refine ⟨e ⟨x, hxS⟩, ?_, ?_⟩
      · show G.Adj (e.symm i).val (e.symm (e ⟨x, hxS⟩)).val
        simpa only [Equiv.symm_apply_apply] using hadj
      · show (e.symm (e ⟨x, hxS⟩)).val = x
        simp only [Equiv.symm_apply_apply]
  rw [← himg, card_image_of_injective _ hfinj]

private lemma colorable_three_quarters
    (hBrooks : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
      (∀ v, (univ.filter (G.Adj v)).card ≤ 3) → G.Colorable 3)
    {n m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < m) :
    G.Colorable (m - m / 4) := by
  let q := m / 4
  let r := m % 4
  have hq_pos : 0 < q := by omega
  by_cases hr : r = 0
  · let cap : Fin q → ℕ := fun _ => 4
    have hsum : ∑ j : Fin q, cap j = m := by
      simp only [cap, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    obtain ⟨p, hp⟩ := weighted_lovasz_partition hq_pos G cap (fun _ => by decide)
      (fun _ => by decide) (by simpa only [hsum] using hdeg)
    have hpart : ∀ j : Fin q, ∃ c : Fin n → Fin 3,
        ∀ u ∈ univ.filter (fun x => p x = j), ∀ v ∈ univ.filter (fun x => p x = j),
          G.Adj u v → c u ≠ c v := by
      intro j
      let S := univ.filter (fun x => p x = j)
      let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let f : Fin S.card → Fin n := fun i => (e.symm i).val
      have hfinj : Function.Injective f := fun a b h => e.symm.injective (Subtype.ext h)
      have hcol : (G.comap (fun i => (e.symm i).val)).Colorable 3 := by
        apply hBrooks S.card (G.comap (fun i => (e.symm i).val)) (comap_cliqueFree hfinj hK)
        intro i
        refine le_trans (le_of_eq (comap_deg_eq G S e i)) ?_
        have hpi : p (e.symm i).val = j := (mem_filter.mp (e.symm i).property).2
        have hlt := hp (e.symm i).val
        have heq : S.filter (G.Adj (e.symm i).val) =
            univ.filter (fun u => G.Adj (e.symm i).val u ∧ p u = p (e.symm i).val) := by
          ext u
          simp only [S, mem_filter, mem_univ, true_and, hpi]
          exact and_comm
        rw [heq]
        have hcap4 : cap (p (e.symm i).val) = 4 := rfl
        omega
      exact colorable_subset_of_comap (by decide) G S hcol
    choose cs hcs using hpart
    have hcard : Fintype.card (Fin q × Fin 3) = m - m / 4 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    let eqv : (Fin q × Fin 3) ≃ Fin (m - m / 4) := Fintype.equivFinOfCardEq hcard
    refine ⟨⟨fun v => eqv (p v, cs (p v) v), ?_⟩⟩
    intro u v huv heq
    have hpair := eqv.injective heq
    have hpuv : p u = p v := congrArg Prod.fst hpair
    have hcuv : cs (p u) u = cs (p v) v := congrArg Prod.snd hpair
    rw [← hpuv] at hcuv
    exact hcs (p u) u (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      v (mem_filter.mpr ⟨mem_univ _, hpuv.symm⟩) huv hcuv
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    have hr_lt : r < 4 := Nat.mod_lt m (by decide)
    let cap : Fin (q + 1) → ℕ := fun j => if j.val < q then 4 else r
    have hcap_pos : ∀ j : Fin (q + 1), 0 < cap j := by
      intro j
      dsimp only [cap]
      split_ifs <;> omega
    have hcap_dvd : ∀ j : Fin (q + 1), cap j ∣ 12 := by
      intro j
      dsimp only [cap]
      split_ifs
      · decide
      · have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with h | h | h <;> rw [h] <;> decide
    have hsum : ∑ j : Fin (q + 1), cap j = m := by
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ j : Fin q, cap j.castSucc = q * 4 := by
        have hconst : ∀ j : Fin q, cap j.castSucc = 4 := fun j => by
          simp only [cap, Fin.val_castSucc, j.isLt, ↓reduceIte]
        simp only [hconst, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h2 : cap (Fin.last q) = r := by
        simp only [cap, Fin.val_last, lt_irrefl, ↓reduceIte]
      rw [h1, h2]
      omega
    obtain ⟨p, hp⟩ := weighted_lovasz_partition (Nat.succ_pos q) G cap hcap_pos hcap_dvd
      (by simpa only [hsum] using hdeg)
    have hpart_q : ∀ j : Fin q, ∃ c : Fin n → Fin 3,
        ∀ u ∈ univ.filter (fun x => p x = j.castSucc),
          ∀ v ∈ univ.filter (fun x => p x = j.castSucc),
            G.Adj u v → c u ≠ c v := by
      intro j
      let S := univ.filter (fun x => p x = j.castSucc)
      let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let f : Fin S.card → Fin n := fun i => (e.symm i).val
      have hfinj : Function.Injective f := fun a b h => e.symm.injective (Subtype.ext h)
      have hcol : (G.comap (fun i => (e.symm i).val)).Colorable 3 := by
        apply hBrooks S.card (G.comap (fun i => (e.symm i).val)) (comap_cliqueFree hfinj hK)
        intro i
        refine le_trans (le_of_eq (comap_deg_eq G S e i)) ?_
        have hpi : p (e.symm i).val = j.castSucc := (mem_filter.mp (e.symm i).property).2
        have hlt := hp (e.symm i).val
        have heq : S.filter (G.Adj (e.symm i).val) =
            univ.filter (fun u => G.Adj (e.symm i).val u ∧ p u = p (e.symm i).val) := by
          ext u
          simp only [S, mem_filter, mem_univ, true_and, hpi]
          exact and_comm
        rw [heq]
        have hcap4 : cap (p (e.symm i).val) = 4 := by
          rw [hpi]
          simp only [cap, Fin.val_castSucc, j.isLt, ↓reduceIte]
        omega
      exact colorable_subset_of_comap (by decide) G S hcol
    choose cs hcs using hpart_q
    have hpart_last : ∃ c : Fin n → Fin r,
        ∀ u ∈ univ.filter (fun x => p x = Fin.last q),
          ∀ v ∈ univ.filter (fun x => p x = Fin.last q),
            G.Adj u v → c u ≠ c v := by
      let S := univ.filter (fun x => p x = Fin.last q)
      let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let f : Fin S.card → Fin n := fun i => (e.symm i).val
      have hcol : (G.comap (fun i => (e.symm i).val)).Colorable r := by
        apply greedy_colorable S.card r (G.comap (fun i => (e.symm i).val))
        intro i
        refine lt_of_eq_of_lt (comap_deg_eq G S e i) ?_
        have hpi : p (e.symm i).val = Fin.last q := (mem_filter.mp (e.symm i).property).2
        have hlt := hp (e.symm i).val
        have heq : S.filter (G.Adj (e.symm i).val) =
            univ.filter (fun u => G.Adj (e.symm i).val u ∧ p u = p (e.symm i).val) := by
          ext u
          simp only [S, mem_filter, mem_univ, true_and, hpi]
          exact and_comm
        rw [heq]
        have hcapr : cap (p (e.symm i).val) = r := by
          rw [hpi]
          simp only [cap, Fin.val_last, lt_irrefl, ↓reduceIte]
        omega
      exact colorable_subset_of_comap hr_pos G S hcol
    obtain ⟨clast, hclast⟩ := hpart_last
    have hcard : Fintype.card ((Fin q × Fin 3) ⊕ Fin r) = m - m / 4 := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      omega
    let eqv : ((Fin q × Fin 3) ⊕ Fin r) ≃ Fin (m - m / 4) := Fintype.equivFinOfCardEq hcard
    let raw : Fin n → (Fin q × Fin 3) ⊕ Fin r := fun v =>
      if h : (p v).val < q then
        Sum.inl (⟨(p v).val, h⟩, cs ⟨(p v).val, h⟩ v)
      else
        Sum.inr (clast v)
    refine ⟨⟨fun v => eqv (raw v), ?_⟩⟩
    intro u v huv heq
    have hraw := eqv.injective heq
    dsimp only [raw] at hraw
    split_ifs at hraw with hu hv hv
    · have hpair := Sum.inl.inj hraw
      have hpval : (p u).val = (p v).val := congrArg (fun x => x.1.val) hpair
      have hpu : p u = (⟨(p u).val, hu⟩ : Fin q).castSucc := Fin.ext rfl
      have hpv : p v = (⟨(p u).val, hu⟩ : Fin q).castSucc := Fin.ext hpval.symm
      have hc : cs ⟨(p u).val, hu⟩ u = cs ⟨(p u).val, hu⟩ v := by
        have h2 := congrArg Prod.snd hpair
        have hfin : (⟨(p u).val, hu⟩ : Fin q) = ⟨(p v).val, hv⟩ := Fin.ext hpval
        simpa only [← hfin] using h2
      exact hcs ⟨(p u).val, hu⟩ u (mem_filter.mpr ⟨mem_univ _, hpu⟩)
        v (mem_filter.mpr ⟨mem_univ _, hpv⟩) huv hc
    · have hpu : p u = Fin.last q := Fin.ext (by have := (p u).isLt; simp only [Fin.val_last]; omega)
      have hpv : p v = Fin.last q := Fin.ext (by have := (p v).isLt; simp only [Fin.val_last]; omega)
      exact hclast u (mem_filter.mpr ⟨mem_univ _, hpu⟩)
        v (mem_filter.mpr ⟨mem_univ _, hpv⟩) huv (Sum.inr.inj hraw)

private lemma global_bare_matching_of_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (hmatch : ∀ A B : Finset (Fin n), Disjoint A B → G.IsIndepSet (A : Set (Fin n)) →
      G.IsIndepSet (B : Set (Fin n)) → Erdos151.H n ≤ A.card + B.card →
      ∃ (M : Finset (Fin n)) (f : Fin n → Fin n), M ⊆ A ∧
        A.card + B.card < Erdos151.H n + M.card ∧ Set.InjOn f (M : Set (Fin n)) ∧
        ∀ a ∈ M, f a ∈ B ∧ G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z)
    {q : ℕ} (_hq : 1 ≤ q) (hcol : G.Colorable q) :
    ∃ (M : Finset (Fin n)) (f : Fin n → Fin n),
      Disjoint M (M.image f) ∧
      Set.InjOn f (M : Set (Fin n)) ∧
      (∀ a ∈ M, G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) ∧
      n ≤ ((q + 1) / 2) * (Erdos151.H n - 1) + M.card := by
  obtain ⟨c⟩ := hcol
  let C : Fin q → Finset (Fin n) := fun i => univ.filter (fun v => c v = i)
  have hCind : ∀ i : Fin q, G.IsIndepSet (C i : Set (Fin n)) := by
    intro i u hu v hv _ hadj
    exact c.valid hadj ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hCsmall : ∀ i : Fin q, (C i).card ≤ Erdos151.H n - 1 := by
    intro i
    have := indep_card_lt G hfail (C i) (hCind i)
    omega
  let k := q / 2
  have hpair : ∀ j : Fin k,
      let i0 : Fin q := ⟨2 * j.val, by omega⟩
      let i1 : Fin q := ⟨2 * j.val + 1, by omega⟩
      ∃ (Mj : Finset (Fin n)) (fj : Fin n → Fin n),
        Mj ⊆ C i0 ∧
        (C i0).card + (C i1).card ≤ (Erdos151.H n - 1) + Mj.card ∧
        Set.InjOn fj (Mj : Set (Fin n)) ∧
        ∀ a ∈ Mj, fj a ∈ C i1 ∧ G.Adj a (fj a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (fj a) z := by
    intro j i0 i1
    by_cases hbig : Erdos151.H n ≤ (C i0).card + (C i1).card
    · have hdis : Disjoint (C i0) (C i1) := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        have h0 : c v = i0 := (mem_filter.mp hv0).2
        have h1 : c v = i1 := (mem_filter.mp hv1).2
        have hval := congrArg Fin.val (h0.symm.trans h1)
        dsimp only [i0, i1] at hval
        omega
      obtain ⟨Mj, fj, hsub, hlt, hinj, hprop⟩ :=
        hmatch (C i0) (C i1) hdis (hCind i0) (hCind i1) hbig
      exact ⟨Mj, fj, hsub, by omega, hinj, hprop⟩
    · refine ⟨∅, id, empty_subset _, ?_, by simp, by simp⟩
      omega
  choose Ms fs hMsub hMcard hMinj hMprop using hpair
  let M : Finset (Fin n) := univ.biUnion Ms
  let f : Fin n → Fin n := fun a =>
    if h : (c a).val / 2 < k then fs ⟨(c a).val / 2, h⟩ a else a
  have hM_mem : ∀ {j : Fin k} {a : Fin n}, a ∈ Ms j →
      (c a).val = 2 * j.val ∧ f a = fs j a ∧
      (c (f a)).val = 2 * j.val + 1 ∧ G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z := by
    intro j a ha
    have haC : a ∈ C ⟨2 * j.val, by omega⟩ := hMsub j ha
    have hca : (c a).val = 2 * j.val := congrArg Fin.val (mem_filter.mp haC).2
    have hdiv : (c a).val / 2 = j.val := by omega
    have hlt : (c a).val / 2 < k := by omega
    have hfa : f a = fs j a := by
      simp only [f, hlt, ↓reduceDIte]
      have hfin : (⟨(c a).val / 2, hlt⟩ : Fin k) = j := Fin.ext hdiv
      rw [hfin]
    have hprop := hMprop j a ha
    have hcfa : (c (f a)).val = 2 * j.val + 1 := by
      rw [hfa]
      exact congrArg Fin.val (mem_filter.mp hprop.1).2
    exact ⟨hca, hfa, hcfa, hfa ▸ hprop.2.1, hfa ▸ hprop.2.2⟩
  have hdisM : Disjoint M (M.image f) := by
    rw [Finset.disjoint_left]
    intro v hvM hvImg
    obtain ⟨j1, _, hj1⟩ := mem_biUnion.mp hvM
    obtain ⟨a, haM, rfl⟩ := mem_image.mp hvImg
    obtain ⟨j2, _, hj2⟩ := mem_biUnion.mp haM
    have h1 := (hM_mem hj1).1
    have h2 := (hM_mem hj2).2.2.1
    omega
  have hinjM : Set.InjOn f (M : Set (Fin n)) := by
    intro a ha b hb hfab
    obtain ⟨j1, _, hj1⟩ := mem_biUnion.mp ha
    obtain ⟨j2, _, hj2⟩ := mem_biUnion.mp hb
    have h1 := hM_mem hj1
    have h2 := hM_mem hj2
    have hjeq : j1 = j2 := Fin.ext (by
      have hc : (c (f a)).val = (c (f b)).val := congrArg (fun x => (c x).val) hfab
      omega)
    subst hjeq
    exact hMinj j1 hj1 hj2 (h1.2.1.symm.trans (hfab.trans h2.2.1))
  have hbareM : ∀ a ∈ M, G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z := by
    intro a ha
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp ha
    exact ⟨(hM_mem hj).2.2.2.1, (hM_mem hj).2.2.2.2⟩
  have hMdisj : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Ms := by
    intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (hM_mem ha1).1
    have h2 := (hM_mem ha2).1
    exact hne (Fin.ext (by omega))
  have hM_card_eq : M.card = ∑ j : Fin k, (Ms j).card :=
    card_biUnion (fun j1 h1 j2 h2 hne => hMdisj h1 h2 hne)
  have hsum_all : ∑ i : Fin q, (C i).card = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := c) (s := (univ : Finset (Fin n)))
      (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at hfib
    exact hfib.symm
  have hsum_pairs : ∑ j : Fin k, ((C ⟨2 * j.val, by omega⟩).card + (C ⟨2 * j.val + 1, by omega⟩).card) ≤
      k * (Erdos151.H n - 1) + M.card := by
    calc ∑ j : Fin k, ((C ⟨2 * j.val, by omega⟩).card + (C ⟨2 * j.val + 1, by omega⟩).card)
        ≤ ∑ j : Fin k, ((Erdos151.H n - 1) + (Ms j).card) := sum_le_sum fun j _ => hMcard j
      _ = (∑ _j : Fin k, (Erdos151.H n - 1)) + ∑ j : Fin k, (Ms j).card := sum_add_distrib
      _ = k * (Erdos151.H n - 1) + M.card := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hM_card_eq]
  have hbound : n ≤ ((q + 1) / 2) * (Erdos151.H n - 1) + M.card := by
    by_cases heven : q % 2 = 0
    · have hq2k : q = 2 * k := by omega
      have hdiv : (q + 1) / 2 = k := by omega
      have hsplit : ∑ i : Fin q, (C i).card =
          ∑ j : Fin k, ((C ⟨2 * j.val, by omega⟩).card + (C ⟨2 * j.val + 1, by omega⟩).card) := by
        let e : Fin k × Fin 2 ≃ Fin q :=
          { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
            invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
            left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        rw [Fin.sum_univ_two]
        rfl
      rw [hdiv]
      calc n = ∑ i : Fin q, (C i).card := hsum_all.symm
        _ = ∑ j : Fin k, ((C ⟨2 * j.val, by omega⟩).card + (C ⟨2 * j.val + 1, by omega⟩).card) := hsplit
        _ ≤ k * (Erdos151.H n - 1) + M.card := hsum_pairs
    · have hq2k1 : q = 2 * k + 1 := by omega
      have hdiv : (q + 1) / 2 = k + 1 := by omega
      let last : Fin q := ⟨2 * k, by omega⟩
      have hsplit : ∑ i : Fin q, (C i).card =
          (C last).card +
          ∑ j : Fin k, ((C ⟨2 * j.val, by omega⟩).card + (C ⟨2 * j.val + 1, by omega⟩).card) := by
        let e : (Fin k × Fin 2) ⊕ Unit ≃ Fin q :=
          { toFun := fun x => match x with
              | Sum.inl p => ⟨2 * p.1.val + p.2.val, by omega⟩
              | Sum.inr () => last
            invFun := fun i =>
              if h : i.val < 2 * k then
                Sum.inl (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
              else
                Sum.inr ()
            left_inv := fun x => by
              cases x with
              | inl p =>
                have hlt : 2 * p.1.val + p.2.val < 2 * k := by omega
                simp only [hlt, ↓reduceDIte]
                exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
              | inr u =>
                cases u
                simp only [last, lt_irrefl, ↓reduceDIte]
            right_inv := fun i => by
              by_cases h : i.val < 2 * k
              · simp only [h, ↓reduceDIte]
                exact Fin.ext (by dsimp; omega)
              · simp only [h, ↓reduceDIte]
                exact Fin.ext (by dsimp [last]; omega) }
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type, add_comm, Fintype.sum_unique, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        rfl
      have hlast := hCsmall last
      rw [hdiv]
      calc n = ∑ i : Fin q, (C i).card := hsum_all.symm
        _ = (C last).card + ∑ j : Fin k, ((C ⟨2 * j.val, by omega⟩).card + (C ⟨2 * j.val + 1, by omega⟩).card) := hsplit
        _ ≤ (Erdos151.H n - 1) + (k * (Erdos151.H n - 1) + M.card) := Nat.add_le_add hlast hsum_pairs
        _ = (k + 1) * (Erdos151.H n - 1) + M.card := by ring
  exact ⟨M, f, hdisM, hinjM, hbareM, hbound⟩

/-- Brooks theorem for subcubic K4-free graphs: every K4-free graph on Fin n
with maximum degree at most 3 is 3-colorable. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card ≤ 3) →
    G.Colorable 3

/-- Strengthened residual problem: any counterexample is unconditionally
(H n - H n / 4)-colorable, satisfies the bare-edge density bound at q0 = H n - H n / 4,
admits a global vertex-disjoint bare-edge matching for every q-coloring, and in
particular admits one of size at least n - ((q0 + 1) / 2) * (H n - 1). -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    let b := (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)).card
    let q0 := Erdos151.H n - Erdos151.H n / 4
    (∀ q : ℕ, 2 ≤ q → G.Colorable q →
      (q - 1) * n ≤ q.choose 2 * (Erdos151.H n - 1) + b) →
    (G.Colorable 8 → 28 ≤ b) →
    (∀ A B : Finset (Fin n), Disjoint A B → G.IsIndepSet (A : Set (Fin n)) →
      G.IsIndepSet (B : Set (Fin n)) → Erdos151.H n ≤ A.card + B.card →
      ∃ (M : Finset (Fin n)) (f : Fin n → Fin n), M ⊆ A ∧
        A.card + B.card < Erdos151.H n + M.card ∧ Set.InjOn f (M : Set (Fin n)) ∧
        ∀ a ∈ M, f a ∈ B ∧ G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) →
    G.Colorable q0 →
    (q0 - 1) * n ≤ q0.choose 2 * (Erdos151.H n - 1) + b →
    (∀ q : ℕ, 1 ≤ q → G.Colorable q →
      ∃ (M : Finset (Fin n)) (f : Fin n → Fin n),
        Disjoint M (M.image f) ∧
        Set.InjOn f (M : Set (Fin n)) ∧
        (∀ a ∈ M, G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) ∧
        n ≤ ((q + 1) / 2) * (Erdos151.H n - 1) + M.card) →
    (∃ (M : Finset (Fin n)) (f : Fin n → Fin n),
      Disjoint M (M.image f) ∧
      Set.InjOn f (M : Set (Fin n)) ∧
      (∀ a ∈ M, G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) ∧
      n ≤ ((q0 + 1) / 2) * (Erdos151.H n - 1) + M.card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1.H2 := by
  intro hBrooks hRest n hn G hK hdeg hbook b hdensity height hmatch
  by_contra hfail
  let q0 := Erdos151.H n - Erdos151.H n / 4
  have hcol0 : G.Colorable q0 :=
    colorable_three_quarters hBrooks (by omega) G hK hdeg
  have hq0_ge2 : 2 ≤ q0 := by omega
  have hdens0 := hdensity q0 hq0_ge2 hcol0
  have hglob : ∀ q : ℕ, 1 ≤ q → G.Colorable q →
      ∃ (M : Finset (Fin n)) (f : Fin n → Fin n),
        Disjoint M (M.image f) ∧
        Set.InjOn f (M : Set (Fin n)) ∧
        (∀ a ∈ M, G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) ∧
        n ≤ ((q + 1) / 2) * (Erdos151.H n - 1) + M.card :=
    fun q hq hcol => global_bare_matching_of_colorable G hfail hmatch hq hcol
  have hglob0 := hglob q0 (by omega) hcol0
  exact hfail (hRest n hn G hK hdeg hbook hdensity height hmatch hcol0 hdens0 hglob hglob0)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1
