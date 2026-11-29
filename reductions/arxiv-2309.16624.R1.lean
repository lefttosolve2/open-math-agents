import OMAStatements.S_arxiv_2309_16624
import Mathlib.Tactic

-- Reduction arxiv-2309.16624.R1 of On generalised majority edge-colourings of graphs
-- Credit: @Corcholog
--
-- Proves the full Pekala-Przybylo conjecture for all bipartite graphs and all k >= 2
-- via de Werra's equitable edge-colouring theorem (proved from scratch by alternating
-- Kempe-swap induction on the edge set).
-- Remaining hypotheses (for non-bipartite graphs):
--   H1: the known cases 2 <= k <= 4 for non-bipartite graphs (Pekala-Przybylo 2024).
--   H2: the open core k >= 5 for non-bipartite graphs.

namespace OMA.R_arxiv_2309_16624_R1

open OMA.S_arxiv_2309_16624

private lemma card_filter_insert_edge {n l : ℕ} (E : Finset (Sym2 (Fin n)))
    (e : Sym2 (Fin n)) (he : e ∉ E) (c : Sym2 (Fin n) → Fin l) (z : Fin n) (i : Fin l) :
    ((insert e E).filter fun f => z ∈ f ∧ c f = i).card =
      (E.filter fun f => z ∈ f ∧ c f = i).card + (if z ∈ e ∧ c e = i then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [he]
  · simp

private lemma card_filter_update_other {n l : ℕ} (E : Finset (Sym2 (Fin n)))
    (e : Sym2 (Fin n)) (he : e ∉ E) (c : Sym2 (Fin n) → Fin l) (col : Fin l)
    (z : Fin n) (i : Fin l) :
    (E.filter fun f => z ∈ f ∧ Function.update c e col f = i).card =
      (E.filter fun f => z ∈ f ∧ c f = i).card := by
  congr 1
  ext f
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hf, hz, hc⟩
  · refine ⟨hf, hz, ?_⟩
    have hne : f ≠ e := fun h => he (h ▸ hf)
    simpa [Function.update, hne] using hc
  · refine ⟨hf, hz, ?_⟩
    have hne : f ≠ e := fun h => he (h ▸ hf)
    simpa [Function.update, hne] using hc

set_option maxHeartbeats 800000 in
private lemma kempe_swap {n l : ℕ} (m : ℕ) :
    ∀ (E : Finset (Sym2 (Fin n))) (side : Fin n → Bool),
      E.card ≤ m →
      (∀ e ∈ E, ∀ x y, e = s(x, y) → side x ≠ side y) →
      ∀ (a b : Fin l), a ≠ b →
      ∀ (c : Sym2 (Fin n) → Fin l) (x : Fin n) (col : Fin l),
        (col = a ∨ col = b) →
        let other : Fin l := if col = a then b else a
        (E.filter fun f => x ∈ f ∧ c f = other).card <
          (E.filter fun f => x ∈ f ∧ c f = col).card →
        ∃ (c' : Sym2 (Fin n) → Fin l) (w : Fin n),
          let want : Fin n → Fin l := fun z => if side z = side x then col else other
          let anti : Fin n → Fin l := fun z => if side z = side x then other else col
          w ≠ x ∧
          (E.filter fun f => w ∈ f ∧ c f = want w).card <
            (E.filter fun f => w ∈ f ∧ c f = anti w).card ∧
          (∀ f, f ∉ E → c' f = c f) ∧
          (∀ z i, i ≠ a → i ≠ b →
            (E.filter fun f => z ∈ f ∧ c' f = i).card =
              (E.filter fun f => z ∈ f ∧ c f = i).card) ∧
          ((E.filter fun f => x ∈ f ∧ c' f = col).card + 1 =
            (E.filter fun f => x ∈ f ∧ c f = col).card) ∧
          ((E.filter fun f => x ∈ f ∧ c' f = other).card =
            (E.filter fun f => x ∈ f ∧ c f = other).card + 1) ∧
          ((E.filter fun f => w ∈ f ∧ c' f = anti w).card + 1 =
            (E.filter fun f => w ∈ f ∧ c f = anti w).card) ∧
          ((E.filter fun f => w ∈ f ∧ c' f = want w).card =
            (E.filter fun f => w ∈ f ∧ c f = want w).card + 1) ∧
          (∀ z, z ≠ x → z ≠ w → ∀ i,
            (E.filter fun f => z ∈ f ∧ c' f = i).card =
              (E.filter fun f => z ∈ f ∧ c f = i).card) := by
  classical
  induction m with
  | zero =>
    intro E side hcard _ a b _ c x col _ other hlt
    have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hE
    simp at hlt
  | succ m ih =>
    intro E side hcard hcross a b hab c x col hcol other hlt
    have hcol_ne_other : col ≠ other := by
      rcases hcol with rfl | rfl
      · simp [other, hab]
      · simp [other, hab.symm]
    have hother_ab : other = a ∨ other = b := by
      rcases hcol with rfl | rfl <;> simp [other, hab.symm]
    have hother_other : (if other = a then b else a) = col := by
      rcases hcol with rfl | rfl <;> simp [other, hab, hab.symm]
    have hpos : 0 < (E.filter fun f => x ∈ f ∧ c f = col).card := by omega
    obtain ⟨e, he_mem⟩ := Finset.card_pos.mp hpos
    obtain ⟨heE, hxe, hce⟩ := Finset.mem_filter.mp he_mem
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    have hxy_side : side x ≠ side y := hcross s(x, y) heE x y rfl
    have hxy_ne : x ≠ y := fun h => hxy_side (congrArg side h)
    let E' := E.erase s(x, y)
    have hE_eq : insert s(x, y) E' = E := Finset.insert_erase heE
    have he_not : s(x, y) ∉ E' := Finset.notMem_erase _ _
    have hE'_card : E'.card ≤ m := by
      have h1 : E'.card + 1 = E.card := Finset.card_erase_add_one heE
      omega
    have hcross' : ∀ f ∈ E', ∀ u v, f = s(u, v) → side u ≠ side v :=
      fun f hf => hcross f (Finset.mem_of_mem_erase hf)
    have hmem_e : ∀ z : Fin n, z ∈ s(x, y) ↔ z = x ∨ z = y := fun z => Sym2.mem_iff
    have hdeg_E : ∀ (d : Sym2 (Fin n) → Fin l) (z : Fin n) (i : Fin l),
        (E.filter fun f => z ∈ f ∧ d f = i).card =
          (E'.filter fun f => z ∈ f ∧ d f = i).card +
            (if (z = x ∨ z = y) ∧ d s(x, y) = i then 1 else 0) := by
      intro d z i
      rw [← hE_eq, card_filter_insert_edge E' s(x, y) he_not d z i]
      simp [hmem_e]
    by_cases hy_gt :
        (E'.filter fun f => y ∈ f ∧ c f = col).card <
          (E'.filter fun f => y ∈ f ∧ c f = other).card
    · -- Case 2: recurse on E' from y with colour other
      have hy_gt' :
          (E'.filter fun f => y ∈ f ∧ c f = (if other = a then b else a)).card <
            (E'.filter fun f => y ∈ f ∧ c f = other).card := by
        simpa [hother_other] using hy_gt
      obtain ⟨c1, w, hwy, hw_lt, hc1_out, hc1_other, hc1_y_dec, hc1_y_inc, hc1_w_dec, hc1_w_inc, hc1_rest⟩ :=
        ih E' side hE'_card hcross' a b hab c y other hother_ab hy_gt'
      have hside_eq : ∀ z : Fin n, (side z = side y) ↔ ¬ (side z = side x) := by
        intro z
        have h : ∀ sz sx sy : Bool, sx ≠ sy → ((sz = sy) ↔ ¬ (sz = sx)) := by decide
        exact h (side z) (side x) (side y) hxy_side
      have hwant_eq : ∀ z : Fin n,
          (if side z = side y then other else (if other = a then b else a)) =
            (if side z = side x then col else other) := by
        intro z
        rw [hother_other]
        by_cases hzx : side z = side x
        · have hzy : ¬ (side z = side y) := mt (hside_eq z).mp (not_not.mpr hzx)
          rw [if_neg hzy, if_pos hzx]
        · have hzy : side z = side y := (hside_eq z).mpr hzx
          rw [if_pos hzy, if_neg hzx]
      have hanti_eq : ∀ z : Fin n,
          (if side z = side y then (if other = a then b else a) else other) =
            (if side z = side x then other else col) := by
        intro z
        rw [hother_other]
        by_cases hzx : side z = side x
        · have hzy : ¬ (side z = side y) := mt (hside_eq z).mp (not_not.mpr hzx)
          rw [if_neg hzy, if_pos hzx]
        · have hzy : side z = side y := (hside_eq z).mpr hzx
          rw [if_pos hzy, if_neg hzx]
      dsimp only at hw_lt hc1_w_dec hc1_w_inc
      simp only [hwant_eq w, hanti_eq w] at hw_lt
      simp only [hanti_eq w] at hc1_w_dec
      simp only [hwant_eq w] at hc1_w_inc
      simp only [hother_other] at hc1_y_inc
      have hwx : w ≠ x := by
        intro heq
        subst heq
        simp only [↓reduceIte] at hw_lt
        have h1 := hdeg_E c w col
        have h2 := hdeg_E c w other
        simp [hce, hcol_ne_other] at h1 h2
        omega
      let c' := Function.update c1 s(x, y) other
      have hc'_val : c' s(x, y) = other := by simp [c']
      have hc'_E' : ∀ z i, (E'.filter fun f => z ∈ f ∧ c' f = i).card =
          (E'.filter fun f => z ∈ f ∧ c1 f = i).card :=
        fun z i => card_filter_update_other E' s(x, y) he_not c1 other z i
      refine ⟨c', w, hwx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- w has anti > want in E
        dsimp only
        have h1 := hdeg_E c w (if side w = side x then other else col)
        have h2 := hdeg_E c w (if side w = side x then col else other)
        simp [hwx, hwy] at h1 h2
        omega
      · -- outside E unchanged
        intro f hfE
        have hne : f ≠ s(x, y) := fun h => hfE (h ▸ heE)
        have hfE' : f ∉ E' := fun h => hfE (Finset.mem_of_mem_erase h)
        simp [c', hne, hc1_out f hfE']
      · -- i ≠ a, b unchanged
        intro z i hia hib
        have hio : i ≠ other := by rcases hother_ab with h | h <;> (rw [h]; assumption)
        have hic : i ≠ col := by rcases hcol with h | h <;> (rw [h]; assumption)
        rw [hdeg_E c' z i, hdeg_E c z i, hc'_E' z i, hc1_other z i hia hib]
        simp [hc'_val, hce, hio.symm, hic.symm]
      · -- at x, col drops by 1
        rw [hdeg_E c' x col, hdeg_E c x col, hc'_E' x col, hc1_rest x hxy_ne hwx.symm col]
        simp [hc'_val, hce, hcol_ne_other.symm]
      · -- at x, other rises by 1
        rw [hdeg_E c' x other, hdeg_E c x other, hc'_E' x other, hc1_rest x hxy_ne hwx.symm other]
        simp [hc'_val, hce, hcol_ne_other]
      · -- at w, anti drops by 1
        rw [hdeg_E c' w _, hdeg_E c w _, hc'_E' w _]
        simp [hwx, hwy, hc1_w_dec]
      · -- at w, want rises by 1
        rw [hdeg_E c' w _, hdeg_E c w _, hc'_E' w _]
        simp [hwx, hwy, hc1_w_inc]
      · -- z ≠ x, w unchanged
        intro z hzx hzw i
        by_cases hzy : z = y
        · subst hzy
          rw [hdeg_E c' z i, hdeg_E c z i, hc'_E' z i]
          by_cases hic : i = col
          · subst hic
            simp [hc'_val, hce, hcol_ne_other.symm]
            omega
          · by_cases hio : i = other
            · subst hio
              simp [hc'_val, hce, hcol_ne_other]
              omega
            · have hia : i ≠ a := by rcases hcol with rfl | rfl <;> simp_all [other]
              have hib : i ≠ b := by rcases hcol with rfl | rfl <;> simp_all [other]
              simp [hc'_val, hce, Ne.symm hic, Ne.symm hio, hc1_other z i hia hib]
        · rw [hdeg_E c' z i, hdeg_E c z i, hc'_E' z i, hc1_rest z hzy hzw i]
          simp [hzx, hzy]
    · -- Case 1: stop at y and swap only e = s(x, y)
      let c' := Function.update c s(x, y) other
      have hc'_val : c' s(x, y) = other := by simp [c']
      have hc'_E' : ∀ z i, (E'.filter fun f => z ∈ f ∧ c' f = i).card =
          (E'.filter fun f => z ∈ f ∧ c f = i).card :=
        fun z i => card_filter_update_other E' s(x, y) he_not c other z i
      have hy_side_ne : ¬ (side y = side x) := fun h => hxy_side h.symm
      refine ⟨c', y, hxy_ne.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hy_side_ne, ↓reduceIte]
        rw [hdeg_E c y other, hdeg_E c y col]
        simp [hce, hcol_ne_other]
        omega
      · intro f hfE
        have hne : f ≠ s(x, y) := fun h => hfE (h ▸ heE)
        simp [c', Function.update, hne]
      · intro z i hia hib
        have hio : i ≠ other := by rcases hother_ab with h | h <;> (rw [h]; assumption)
        have hic : i ≠ col := by rcases hcol with h | h <;> (rw [h]; assumption)
        rw [hdeg_E c' z i, hdeg_E c z i, hc'_E' z i]
        simp [hc'_val, hce, hio.symm, hic.symm]
      · rw [hdeg_E c' x col, hdeg_E c x col, hc'_E' x col]
        simp [hc'_val, hce, hcol_ne_other.symm]
      · rw [hdeg_E c' x other, hdeg_E c x other, hc'_E' x other]
        simp [hc'_val, hce, hcol_ne_other]
      · simp only [hy_side_ne, ↓reduceIte]
        rw [hdeg_E c' y col, hdeg_E c y col, hc'_E' y col]
        simp [hc'_val, hce, hcol_ne_other.symm]
      · simp only [hy_side_ne, ↓reduceIte]
        rw [hdeg_E c' y other, hdeg_E c y other, hc'_E' y other]
        simp [hc'_val, hce, hcol_ne_other]
      · intro z hzx hzy i
        rw [hdeg_E c' z i, hdeg_E c z i, hc'_E' z i]
        simp [hzx, hzy]

private lemma equitable_bipartite {n l : ℕ} (hl : 0 < l) (side : Fin n → Bool)
    (E : Finset (Sym2 (Fin n)))
    (hcross : ∀ e ∈ E, ∀ x y, e = s(x, y) → side x ≠ side y) :
    ∃ c : Sym2 (Fin n) → Fin l,
      ∀ (v : Fin n) (i j : Fin l),
        (E.filter fun f => v ∈ f ∧ c f = i).card ≤
          (E.filter fun f => v ∈ f ∧ c f = j).card + 1 := by
  classical
  induction E using Finset.induction with
  | empty =>
    refine ⟨fun _ => ⟨0, hl⟩, fun v i j => by simp⟩
  | @insert e E he ih =>
    have hcross' : ∀ f ∈ E, ∀ x y, f = s(x, y) → side x ≠ side y :=
      fun f hf => hcross f (Finset.mem_insert_of_mem hf)
    obtain ⟨c, heq⟩ := ih hcross'
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
    have huv_side : side u ≠ side v := hcross s(u, v) (Finset.mem_insert_self _ _) u v rfl
    have huv_ne : u ≠ v := fun h => huv_side (congrArg side h)
    have hne_fin : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, Finset.mem_univ _⟩
    obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin l => (E.filter fun f => u ∈ f ∧ c f = i).card) hne_fin
    obtain ⟨b, _, hb_min⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin l => (E.filter fun f => v ∈ f ∧ c f = i).card) hne_fin
    have finish : ∀ c1 : Sym2 (Fin n) → Fin l,
        (∀ w i j, (E.filter fun f => w ∈ f ∧ c1 f = i).card ≤
          (E.filter fun f => w ∈ f ∧ c1 f = j).card + 1) →
        (∀ j, (E.filter fun f => u ∈ f ∧ c1 f = b).card ≤
          (E.filter fun f => u ∈ f ∧ c1 f = j).card) →
        (∀ j, (E.filter fun f => v ∈ f ∧ c1 f = b).card ≤
          (E.filter fun f => v ∈ f ∧ c1 f = j).card) →
        ∃ c' : Sym2 (Fin n) → Fin l,
          ∀ (w : Fin n) (i j : Fin l),
            ((insert s(u, v) E).filter fun f => w ∈ f ∧ c' f = i).card ≤
              ((insert s(u, v) E).filter fun f => w ∈ f ∧ c' f = j).card + 1 := by
      intro c1 heq1 hu1 hv1
      let c' := Function.update c1 s(u, v) b
      refine ⟨c', fun w i j => ?_⟩
      rw [card_filter_insert_edge E s(u, v) he c' w i,
          card_filter_insert_edge E s(u, v) he c' w j,
          card_filter_update_other E s(u, v) he c1 b w i,
          card_filter_update_other E s(u, v) he c1 b w j]
      simp only [c', Function.update_self, Sym2.mem_iff]
      by_cases hwu : w = u
      · subst hwu
        have h1 := hu1 j
        have h2 := heq1 w i j
        split_ifs with hi hj
        · omega
        · rcases hi with ⟨_, rfl⟩; omega
        · omega
        · omega
      · by_cases hwv : w = v
        · subst hwv
          have h1 := hv1 j
          have h2 := heq1 w i j
          split_ifs with hi hj
          · omega
          · rcases hi with ⟨_, rfl⟩; omega
          · omega
          · omega
        · simp only [hwu, hwv, or_self, false_and, ↓reduceIte, add_zero]
          exact heq1 w i j
    by_cases hub_eq : (E.filter fun f => u ∈ f ∧ c f = b).card ≤
        (E.filter fun f => u ∈ f ∧ c f = a).card
    · exact finish c heq (fun j => hub_eq.trans (ha_min j (Finset.mem_univ j)))
        (fun j => hb_min j (Finset.mem_univ j))
    · have hab : a ≠ b := by
        intro h
        subst h
        omega
      have hlt : (E.filter fun f => u ∈ f ∧ c f = a).card <
          (E.filter fun f => u ∈ f ∧ c f = b).card := by omega
      have hlt' : (E.filter fun f => u ∈ f ∧ c f = (if b = a then b else a)).card <
          (E.filter fun f => u ∈ f ∧ c f = b).card := by
        simpa [hab.symm] using hlt
      obtain ⟨c1, w, hwu, hw_lt, _, hc1_other, hc1_u_dec, hc1_u_inc, hc1_w_dec, hc1_w_inc, hc1_rest⟩ :=
        kempe_swap E.card E side le_rfl hcross' a b hab c u b (Or.inr rfl) hlt'
      simp only [hab.symm, ↓reduceIte] at hw_lt hc1_u_dec hc1_u_inc hc1_w_dec hc1_w_inc
      have hwv : w ≠ v := by
        intro h
        subst h
        have hv_side : ¬ (side w = side u) := fun hs => huv_side hs.symm
        simp only [hv_side, ↓reduceIte] at hw_lt
        have := hb_min a (Finset.mem_univ a)
        omega
      have heq1 : ∀ z i j, (E.filter fun f => z ∈ f ∧ c1 f = i).card ≤
          (E.filter fun f => z ∈ f ∧ c1 f = j).card + 1 := by
        intro z i j
        by_cases hzu : z = u
        · subst hzu
          have hua : (E.filter fun f => z ∈ f ∧ c f = b).card =
              (E.filter fun f => z ∈ f ∧ c f = a).card + 1 := by
            have := heq z b a
            omega
          have hval : ∀ k, (E.filter fun f => z ∈ f ∧ c1 f = k).card =
              if k = b then (E.filter fun f => z ∈ f ∧ c f = a).card
              else if k = a then (E.filter fun f => z ∈ f ∧ c f = b).card
              else (E.filter fun f => z ∈ f ∧ c f = k).card := by
            intro k
            by_cases hkb : k = b
            · subst hkb; simp; omega
            · by_cases hka : k = a
              · subst hka; simp [hab]; omega
              · simp [hkb, hka, hc1_other z k hka hkb]
          rw [hval i, hval j]
          have := heq z i j; have := heq z a j; have := heq z b j
          have := heq z i a; have := heq z i b
          split_ifs <;> omega
        · by_cases hzw : z = w
          · subst hzw
            set aw := if side z = side u then a else b
            set bw := if side z = side u then b else a
            have haw_ne : aw ≠ bw := by
              by_cases h : side z = side u <;> simp [aw, bw, h, hab, hab.symm]
            have hstep_w : (E.filter fun f => z ∈ f ∧ c f = aw).card =
                (E.filter fun f => z ∈ f ∧ c f = bw).card + 1 := by
              have := heq z aw bw
              omega
            have hval : ∀ k, (E.filter fun f => z ∈ f ∧ c1 f = k).card =
                if k = aw then (E.filter fun f => z ∈ f ∧ c f = bw).card
                else if k = bw then (E.filter fun f => z ∈ f ∧ c f = aw).card
                else (E.filter fun f => z ∈ f ∧ c f = k).card := by
              intro k
              by_cases hka : k = aw
              · subst hka; simp; omega
              · by_cases hkb : k = bw
                · subst hkb; simp [haw_ne.symm]; omega
                · have hk1 : k ≠ a := by
                    by_cases h : side z = side u <;> simp_all [aw, bw]
                  have hk2 : k ≠ b := by
                    by_cases h : side z = side u <;> simp_all [aw, bw]
                  simp [hka, hkb, hc1_other z k hk1 hk2]
            rw [hval i, hval j]
            have := heq z i j; have := heq z aw j; have := heq z bw j
            have := heq z i aw; have := heq z i bw
            split_ifs <;> omega
          · rw [hc1_rest z hzu hzw i, hc1_rest z hzu hzw j]
            exact heq z i j
      have hu1 : ∀ j, (E.filter fun f => u ∈ f ∧ c1 f = b).card ≤
          (E.filter fun f => u ∈ f ∧ c1 f = j).card := by
        intro j
        have hua : (E.filter fun f => u ∈ f ∧ c f = b).card =
            (E.filter fun f => u ∈ f ∧ c f = a).card + 1 := by
          have := heq u b a
          omega
        by_cases hjb : j = b
        · subst hjb; exact le_rfl
        · by_cases hja : j = a
          · subst hja; omega
          · rw [hc1_other u j hja hjb]
            have := ha_min j (Finset.mem_univ j)
            omega
      have hv1 : ∀ j, (E.filter fun f => v ∈ f ∧ c1 f = b).card ≤
          (E.filter fun f => v ∈ f ∧ c1 f = j).card := by
        intro j
        rw [hc1_rest v huv_ne.symm hwv.symm b, hc1_rest v huv_ne.symm hwv.symm j]
        exact hb_min j (Finset.mem_univ j)
      exact finish c1 heq1 hu1 hv1

private lemma bipartite_case {k n : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v, k ^ 2 ≤ G.degree v)
    (hbip : ∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) :
    ∃ c : Sym2 (Fin n) → Fin (k + 1), IsMajorityEdgeColouring G k c := by
  classical
  obtain ⟨side, hside⟩ := hbip
  have hcross : ∀ e ∈ G.edgeFinset, ∀ x y, e = s(x, y) → side x ≠ side y := by
    intro e he x y hxy
    subst hxy
    exact hside x y (SimpleGraph.mem_edgeFinset.mp he)
  obtain ⟨c, heq⟩ := equitable_bipartite (Nat.succ_pos k) side G.edgeFinset hcross
  refine ⟨c, fun v i => ?_⟩
  have hbij : ∀ j : Fin (k + 1),
      ((G.neighborFinset v).filter fun w => c s(v, w) = j).card =
        (G.edgeFinset.filter fun e => v ∈ e ∧ c e = j).card := by
    intro j
    apply Finset.card_bij (fun w _ => s(v, w))
    · intro w hw
      obtain ⟨hwn, hcw⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hwn),
        Sym2.mem_mk_left v w, hcw⟩
    · intro w1 _ w2 _ heq_s
      have := Sym2.eq_iff.mp heq_s
      rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      obtain ⟨heG, hve, hce⟩ := Finset.mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact ⟨w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr (SimpleGraph.mem_edgeFinset.mp heG), hce⟩, rfl⟩
  have hsum : ∑ j : Fin (k + 1), ((G.neighborFinset v).filter fun w => c s(v, w) = j).card =
      G.degree v := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
  have hle_all : ∀ j : Fin (k + 1),
      ((G.neighborFinset v).filter fun w => c s(v, w) = i).card ≤
        ((G.neighborFinset v).filter fun w => c s(v, w) = j).card + (if j = i then 0 else 1) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [hji, ↓reduceIte]
      rw [hbij i, hbij j]
      exact heq v i j
  have hsum_le : (k + 1) * ((G.neighborFinset v).filter fun w => c s(v, w) = i).card ≤
      G.degree v + k := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle_all j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [Finset.sum_add_distrib, hsum] at h1
    have h2 : (∑ j : Fin (k + 1), if j = i then (0 : ℕ) else 1) = k := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      have : (Finset.univ.filter fun j : Fin (k + 1) => ¬ j = i) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    omega
  have hd := hdeg v
  nlinarith

/-- Known cases 2 <= k <= 4 for non-bipartite graphs (Pekala-Przybylo 2024). -/
def H1 : Prop :=
  ∀ (k n : ℕ), 2 ≤ k → k ≤ 4 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (¬ ∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    (∀ v, k ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 (Fin n) → Fin (k + 1), IsMajorityEdgeColouring G k c

/-- Open core: k >= 5 for non-bipartite graphs. -/
def H2 : Prop :=
  ∀ (k n : ℕ), 5 ≤ k → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (¬ ∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    (∀ v, k ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 (Fin n) → Fin (k + 1), IsMajorityEdgeColouring G k c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16624.main := by
  intro h1 h2 k n hk G _ hdeg
  by_cases hbip : ∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v
  · exact bipartite_case hk G hdeg hbip
  · by_cases hk4 : k ≤ 4
    · exact h1 k n hk hk4 G hbip hdeg
    · exact h2 k n (by omega) G hbip hdeg

end OMA.R_arxiv_2309_16624_R1
