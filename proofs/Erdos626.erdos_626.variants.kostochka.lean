import FormalConjectures.ErdosProblems.«626»

namespace OMA.E626
open SimpleGraph Finset Filter Real

variable {n R : ℕ}

def key (u v : Fin n) : Fin n × Fin n := (min u v, max u v)
def Gr (g : Fin n × Fin n → Fin R) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => (g (key u v)).val = 0
open scoped Classical in
noncomputable def T (g : Fin n × Fin n → Fin R) (j : ℕ) : Finset (Fin (j + 3) → Fin n) :=
  univ.filter fun x => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))
open scoped Classical in
noncomputable def D (g : Fin n × Fin n → Fin R) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun v => ∃ w : (Gr g).Walk v v, w.IsCycle ∧ w.length ≤ m
def I (S : Finset (Fin n)) : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 < p.2

lemma Gr_adj {g : Fin n × Fin n → Fin R} {u v : Fin n} : (Gr g).Adj u v ↔ u ≠ v ∧ (g (key u v)).val = 0 := by
  simp only [Gr, fromRel_adj, key, min_comm, max_comm]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.elim id (by rw [min_comm, max_comm]; exact id)⟩, fun ⟨h, h'⟩ => ⟨h, Or.inl h'⟩⟩

lemma card_constrained (E : Finset (Fin n × Fin n)) (A : Finset (Fin R)) :
    (univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ A).card * R ^ E.card = A.card ^ E.card * R ^ (n * n) := by
  classical
  have hset : univ.filter (fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ A) = Fintype.piFinset fun p => if p ∈ E then A else univ := by
    ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h p => by split_ifs with hp; exact h p hp; exact mem_univ _, fun h p hp => by have := h p; rwa [if_pos hp] at this⟩
  rw [hset, Fintype.card_piFinset]
  simp_rw [show ∀ p : Fin n × Fin n, ((if p ∈ E then A else univ) : Finset (Fin R)).card = if p ∈ E then A.card else R from
    fun p => by split_ifs <;> simp]
  rw [prod_ite, prod_const, prod_const]
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n))) (· ∈ E)
  have h2 : univ.filter (fun p : Fin n × Fin n => p ∈ E) = E := by ext; simp
  rw [h2] at h1 ⊢; rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  rw [mul_assoc, ← pow_add]; congr 2; omega

lemma sum_card_T (j : ℕ) : (∑ g : Fin n × Fin n → Fin R, (T g j).card) * R ^ (j + 3) ≤ n ^ (j + 3) * R ^ (n * n) := by
  classical
  have hswap : ∑ g : Fin n × Fin n → Fin R, (T g j).card =
      ∑ x : Fin (j + 3) → Fin n, (univ.filter fun g : Fin n × Fin n → Fin R => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))).card := by
    simp only [T, card_filter]; convert sum_comm
  rw [hswap, sum_mul]
  calc _ ≤ ∑ _x : Fin (j + 3) → Fin n, R ^ (n * n) := sum_le_sum fun x _ => by
        by_cases hx : Function.Injective x
        · have hki : Function.Injective fun k => key (x k) (x (k + 1)) := fun k k' h => by
            simp only [key, Prod.mk.injEq] at h
            have hpair : (x k = x k' ∧ x (k + 1) = x (k' + 1)) ∨ (x k = x (k' + 1) ∧ x (k + 1) = x k') := by
              rcases le_total (x k) (x (k + 1)) with h1 | h1 <;> rcases le_total (x k') (x (k' + 1)) with h2 | h2
              · rw [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2] at h; exact Or.inl h
              · rw [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2] at h; exact Or.inr h
              · rw [min_eq_right h1, min_eq_left h2, max_eq_left h1, max_eq_right h2] at h; exact Or.inr ⟨h.2, h.1⟩
              · rw [min_eq_right h1, min_eq_right h2, max_eq_left h1, max_eq_left h2] at h; exact Or.inl ⟨h.2, h.1⟩
            rcases hpair with ⟨h1, -⟩ | ⟨h1, h2⟩
            · exact hx h1
            · exfalso; have e1 := congrArg Fin.val (hx h1); have e2 := congrArg Fin.val (hx h2)
              rw [Fin.val_add_one] at e1 e2; have := k.isLt; have := k'.isLt
              split_ifs at e1 e2 with c1 c2 c2 <;> simp only [Fin.ext_iff, Fin.val_last] at c1 c2 <;> omega
          set E := univ.image fun k => key (x k) (x (k + 1))
          have hEc : E.card = j + 3 := by rw [card_image_of_injective _ hki]; simp
          have hsub : univ.filter (fun g : Fin n × Fin n → Fin R => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))) ⊆
              univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ univ.filter fun r : Fin R => r.val = 0 := fun g hg => by
            simp only [mem_filter, mem_univ, true_and] at hg ⊢; intro p hp; obtain ⟨k, -, rfl⟩ := mem_image.1 hp; exact (Gr_adj.1 (hg.2 k)).2
          have hc := card_constrained (R := R) E (univ.filter fun r : Fin R => r.val = 0); rw [hEc] at hc
          have hA : (univ.filter fun r : Fin R => r.val = 0).card ≤ 1 := card_le_one.2 fun a ha b hb => Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
          calc _ ≤ _ * R ^ (j + 3) := Nat.mul_le_mul_right _ (card_le_card hsub)
            _ = _ := hc
            _ ≤ 1 ^ (j + 3) * R ^ (n * n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA _)
            _ = R ^ (n * n) := by simp
        · rw [show univ.filter (fun g : Fin n × Fin n → Fin R => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))) = ∅ by ext; simp [hx]]; simp
    _ = n ^ (j + 3) * R ^ (n * n) := by simp

lemma card_D_le (g : Fin n × Fin n → Fin R) (m : ℕ) : (D g m).card ≤ ∑ j ∈ range (m - 2), (T g j).card := by
  classical
  have hsub : D g m ⊆ (range (m - 2)).biUnion fun j => (T g j).image fun x => x 0 := fun v hv => by
    obtain ⟨w, hc, hl⟩ := (mem_filter.1 hv).2; have hL3 := hc.three_le_length; set j := w.length - 3
    let x : Fin (j + 3) → Fin n := fun k => w.getVert k.val
    refine mem_biUnion.2 ⟨j, mem_range.2 (by omega), mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, fun a b hab => Fin.ext (hc.getVert_injOn' (by simp only [Set.mem_setOf_eq]; have := a.isLt; omega) (by simp only [Set.mem_setOf_eq]; have := b.isLt; omega) hab), fun k => ?_⟩, by simp [x]⟩⟩
    by_cases hk : k = Fin.last (j + 2)
    · have h1 : (k + 1 : Fin (j + 3)) = 0 := by rw [hk]; exact Fin.last_add_one _
      have h2 : x (k + 1) = w.getVert w.length := by simp only [x, h1, Fin.val_zero, Walk.getVert_zero, Walk.getVert_length]
      have h3 : (k : ℕ) = w.length - 1 := by rw [hk]; simp; omega
      have := w.adj_getVert_succ (i := w.length - 1) (by omega)
      rw [show w.length - 1 + 1 = w.length by omega] at this; rw [h2]; simp only [x, h3]; exact this
    · have h1 : ((k + 1 : Fin (j + 3)) : ℕ) = k + 1 := by rw [Fin.val_add_one, if_neg hk]
      simp only [x, h1]; exact w.adj_getVert_succ (i := k) (by have := k.isLt; omega)
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

lemma exists_good (hn : 0 < n) (hR : 0 < R) (m t : ℕ) (hm : 1 ≤ m)
    (hcyc : ∀ j ∈ range (m - 2), 4 * m * n ^ (j + 3) ≤ n * R ^ (j + 3))
    (hind : 4 * n.choose t * (R - 1) ^ ((t * t - t) / 2) < R ^ ((t * t - t) / 2)) :
    ∃ g : Fin n × Fin n → Fin R, n > 2 * (D g m).card ∧
      ∀ S : Finset (Fin n), S.card = t → ¬ ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0 := by
  classical
  set N := n * n; set e := (t * t - t) / 2
  have hsumD : 4 * ∑ g : Fin n × Fin n → Fin R, (D g m).card ≤ n * R ^ N := by
    have hX : ∀ j ∈ range (m - 2), 4 * m * ∑ g : Fin n × Fin n → Fin R, (T g j).card ≤ n * R ^ N := fun j hj =>
      Nat.le_of_mul_le_mul_right (by
        calc 4 * m * (∑ g : Fin n × Fin n → Fin R, (T g j).card) * R ^ (j + 3)
            = 4 * m * ((∑ g : Fin n × Fin n → Fin R, (T g j).card) * R ^ (j + 3)) := by ring
          _ ≤ 4 * m * (n ^ (j + 3) * R ^ N) := Nat.mul_le_mul_left _ (sum_card_T j)
          _ = (4 * m * n ^ (j + 3)) * R ^ N := by ring
          _ ≤ (n * R ^ (j + 3)) * R ^ N := Nat.mul_le_mul_right _ (hcyc j hj)
          _ = n * R ^ N * R ^ (j + 3) := by ring) (pow_pos hR _)
    have h1 : ∑ g : Fin n × Fin n → Fin R, (D g m).card ≤ ∑ j ∈ range (m - 2), ∑ g : Fin n × Fin n → Fin R, (T g j).card := by
      rw [sum_comm]; exact sum_le_sum fun g _ => card_D_le g m
    have h2 : m * (4 * ∑ j ∈ range (m - 2), ∑ g : Fin n × Fin n → Fin R, (T g j).card) ≤ m * (n * R ^ N) := by
      rw [mul_sum, mul_sum]
      calc _ ≤ ∑ _j ∈ range (m - 2), n * R ^ N := sum_le_sum fun j hj => by have := hX j hj; linarith
        _ = (m - 2) * (n * R ^ N) := by simp
        _ ≤ m * (n * R ^ N) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have := Nat.le_of_mul_le_mul_left h2 (by omega); omega
  set bad1 := univ.filter fun g : Fin n × Fin n → Fin R => n ≤ 2 * (D g m).card
  have hb1 : 2 * bad1.card ≤ R ^ N := by
    have h1 : n * bad1.card ≤ ∑ g ∈ bad1, 2 * (D g m).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun g hg => (mem_filter.1 hg).2
    have h2 : ∑ g ∈ bad1, 2 * (D g m).card ≤ 2 * ∑ g : Fin n × Fin n → Fin R, (D g m).card := by
      rw [mul_sum]; exact sum_le_sum_of_subset (subset_univ _)
    exact Nat.le_of_mul_le_mul_left (by
      have : n * (2 * bad1.card) = 2 * (n * bad1.card) := by ring
      omega) hn
  set bad2 := univ.filter fun g : Fin n × Fin n → Fin R => ∃ S ∈ powersetCard t (univ : Finset (Fin n)),
    ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0
  have hb2 : 4 * bad2.card < R ^ N := by
    have hsub : bad2 ⊆ (powersetCard t (univ : Finset (Fin n))).biUnion fun S =>
        univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0 := fun g hg => by
      obtain ⟨S, hS, hp⟩ := (mem_filter.1 hg).2; exact mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    have hnz : (univ.filter fun r : Fin R => r.val ≠ 0).card = R - 1 := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin R))) fun r : Fin R => r.val = 0
      have h2 : univ.filter (fun r : Fin R => r.val = 0) = {⟨0, hR⟩} := by ext r; simp [Fin.ext_iff]
      rw [h2, card_singleton, card_univ, Fintype.card_fin] at h1; simp only [ne_eq]; omega
    have hI2 : ∀ S : Finset (Fin n), 2 * (I S).card = S.card * S.card - S.card := fun S => by
      rw [← offDiag_card]
      have hsplit : S.offDiag = I S ∪ (S ×ˢ S).filter fun p => p.2 < p.1 := by
        ext ⟨a, b⟩; simp only [mem_offDiag, I, mem_union, mem_filter, mem_product]
        exact ⟨fun ⟨ha, hb, hab⟩ => (lt_or_gt_of_ne hab).imp (⟨⟨ha, hb⟩, ·⟩) (⟨⟨ha, hb⟩, ·⟩),
          fun h => h.elim (fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, h.ne⟩) (fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, h.ne'⟩)⟩
      have hdisj : Disjoint (I S) ((S ×ˢ S).filter fun p => p.2 < p.1) :=
        disjoint_left.2 fun ⟨_, _⟩ h1 h2 => lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
      have hswap : ((S ×ˢ S).filter fun p => p.2 < p.1).card = (I S).card := card_bij (fun p _ => (p.2, p.1))
        (fun ⟨a, b⟩ h => by simp only [I, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
        (fun ⟨a, b⟩ h => ⟨(b, a), by simp only [I, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩)
      rw [hsplit, card_union_of_disjoint hdisj, hswap]; ring
    have heach : ∀ S ∈ powersetCard t (univ : Finset (Fin n)),
        (univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0).card * R ^ e = (R - 1) ^ e * R ^ N := fun S hS => by
      have hIc : (I S).card = e := by have := hI2 S; rw [(mem_powersetCard.1 hS).2] at this; omega
      have := card_constrained (R := R) (I S) (univ.filter fun r : Fin R => r.val ≠ 0); rwa [hnz, hIc] at this
    have h1 : bad2.card * R ^ e ≤ n.choose t * ((R - 1) ^ e * R ^ N) :=
      calc bad2.card * R ^ e ≤ _ * R ^ e := Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ _S ∈ powersetCard t (univ : Finset (Fin n)), (R - 1) ^ e * R ^ N := by rw [sum_mul]; exact sum_congr rfl heach
        _ = n.choose t * ((R - 1) ^ e * R ^ N) := by simp
    exact Nat.lt_of_mul_lt_mul_right (by
      calc 4 * bad2.card * R ^ e = 4 * (bad2.card * R ^ e) := by ring
        _ ≤ 4 * (n.choose t * ((R - 1) ^ e * R ^ N)) := Nat.mul_le_mul_left _ h1
        _ = (4 * n.choose t * (R - 1) ^ e) * R ^ N := by ring
        _ < R ^ e * R ^ N := Nat.mul_lt_mul_of_pos_right hind (pow_pos hR _)
        _ = R ^ N * R ^ e := by ring)
  have hlt : (bad1 ∪ bad2).card < (univ : Finset (Fin n × Fin n → Fin R)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_prod]; simp only [Fintype.card_fin]
    change _ < R ^ N; have := card_union_le bad1 bad2; omega
  obtain ⟨g, -, hg⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨g, by_contra fun h => hg (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega⟩)),
    fun S hS hp => hg (mem_union_right _ (mem_filter.2 ⟨mem_univ _, S, mem_powersetCard.2 ⟨subset_univ _, hS⟩, hp⟩))⟩

lemma big (hn : 0 < n) (hR : 0 < R) (m t : ℕ) (hm : 1 ≤ m)
    (hcyc : ∀ j ∈ range (m - 2), 4 * m * n ^ (j + 3) ≤ n * R ^ (j + 3))
    (hind : 4 * n.choose t * (R - 1) ^ ((t * t - t) / 2) < R ^ ((t * t - t) / 2)) :
    ∃ c : ℕ, (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c) ∧ n < 2 * (c * (t - 1)) := by
  classical
  obtain ⟨g, hD, hI⟩ := exists_good hn hR m t hm hcyc hind
  set Dg := D g m
  let G' : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => (Gr g).Adj u v ∧ u ∉ Dg ∧ v ∉ Dg
  have hG' : ∀ u v, G'.Adj u v ↔ (Gr g).Adj u v ∧ u ∉ Dg ∧ v ∉ Dg := fun u v => by
    simp only [G', fromRel_adj]
    exact ⟨fun ⟨_, h⟩ => h.elim id fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.ne, Or.inl h⟩⟩
  have hle : G' ≤ Gr g := fun u v h => ((hG' u v).1 h).1
  have hgirth : (m : ℕ∞) < G'.egirth := by
    rw [← ENat.add_one_le_iff (ENat.coe_ne_top m), SimpleGraph.le_egirth]
    intro a w hw; by_contra hlt
    have hL : w.length ≤ m := by_contra fun h => hlt (by exact_mod_cast (by omega : m + 1 ≤ w.length))
    have hadj := w.adj_getVert_succ (i := 0) (by have := hw.three_le_length; omega)
    rw [Walk.getVert_zero] at hadj
    exact ((hG' _ _).1 hadj).2.1 (mem_filter.2 ⟨mem_univ _, w.mapLe hle, hw.mapLe hle, by rw [Walk.length_mapLe]; exact hL⟩)
  have hfin : G'.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) SimpleGraph.chromaticNumber_le_card
  set c := G'.chromaticNumber.toNat
  refine ⟨c, ⟨G', hgirth, (ENat.coe_toNat hfin).symm⟩, ?_⟩
  obtain ⟨C⟩ := G'.colorable_chromaticNumber_of_fintype
  set K := (univ : Finset (Fin n)) \ Dg
  have hKc : K.card = n - Dg.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hclass : ∀ i : Fin c, (K.filter fun v => C v = i).card ≤ t - 1 := fun i => by_contra fun hcon => by
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (by omega : t ≤ (K.filter fun v => C v = i).card)
    refine hI S hSc fun ⟨a, b⟩ hp => ?_
    simp only [I, mem_filter, mem_product] at hp
    have ha := mem_filter.1 (hS hp.1.1); have hb := mem_filter.1 (hS hp.1.2)
    refine mem_filter.2 ⟨mem_univ _, fun h0 => ?_⟩
    have hadj : (Gr g).Adj a b := Gr_adj.2 ⟨hp.2.ne, by rwa [key, min_eq_left hp.2.le, max_eq_right hp.2.le]⟩
    exact C.valid ((hG' a b).2 ⟨hadj, (mem_sdiff.1 ha.1).2, (mem_sdiff.1 hb.1).2⟩) (ha.2.trans hb.2.symm)
  have hKle : K.card ≤ c * (t - 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun v => C v) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    exact (sum_le_sum fun i _ => hclass i).trans (by simp)
  omega

lemma numB2 (n R t : ℕ) (hR : 1 ≤ R) (ht1 : 1 ≤ t) (ht : R * (2 * n + 6) ≤ (t - 1) ^ 2) :
    4 * n.choose t * (R - 1) ^ ((t * t - t) / 2) < R ^ ((t * t - t) / 2) := by
  set e := (t * t - t) / 2
  have he2 : 2 * e = t * t - t := Nat.two_mul_div_two_of_even (by simpa [Nat.mul_sub_one] using Nat.even_mul_pred_self t)
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have heR : 2 * (e : ℝ) = t * t - t := by
    have : ((2 * e : ℕ) : ℝ) = ((t * t - t : ℕ) : ℝ) := by exact_mod_cast he2
    rw [Nat.cast_sub (Nat.le_mul_self t)] at this; push_cast at this; linarith
  have htR' : (R : ℝ) * (2 * n + 6) ≤ ((t : ℝ) - 1) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 ht; push_cast [Nat.cast_sub ht1] at this; exact this
  have heR2 : (n : ℝ) + 3 ≤ e / R := by rw [le_div_iff₀ hRpos]; nlinarith
  suffices h : 4 * (n.choose t : ℝ) * ((R : ℝ) - 1) ^ e < (R : ℝ) ^ e by
    rw [← show ((R - 1 : ℕ) : ℝ) = R - 1 by rw [Nat.cast_sub hR]; simp] at h; exact_mod_cast h
  have hch : (n.choose t : ℝ) ≤ exp n :=
    calc (n.choose t : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n t
      _ ≤ exp 1 ^ n := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) n
      _ = exp n := by rw [← exp_nat_mul]; simp
  have hb0 : 0 ≤ 1 - 1 / (R : ℝ) := sub_nonneg.2 ((div_le_one hRpos).2 hRR)
  have hpow : (1 - 1 / (R : ℝ)) ^ e ≤ exp (-(e / (R : ℝ))) :=
    calc _ ≤ exp (-(1 / (R : ℝ))) ^ e := pow_le_pow_left₀ hb0 (by linarith [add_one_le_exp (-(1 / (R : ℝ)))]) e
      _ = exp (-(e / (R : ℝ))) := by rw [← exp_nat_mul]; congr 1; ring
  have h3 : exp n * exp (-(e / (R : ℝ))) ≤ exp (-3) := by rw [← exp_add, exp_le_exp]; linarith
  have h4 : 4 * exp (-3) < 1 := by
    rw [exp_neg, mul_inv_lt_iff₀ (exp_pos 3)]; linarith [add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)]
  rw [show (R : ℝ) - 1 = R * (1 - 1 / R) by field_simp, mul_pow]
  calc 4 * (n.choose t : ℝ) * ((R : ℝ) ^ e * (1 - 1 / (R : ℝ)) ^ e)
      ≤ 4 * exp n * ((R : ℝ) ^ e * exp (-(e / (R : ℝ)))) := by gcongr
    _ = (R : ℝ) ^ e * (4 * (exp n * exp (-(e / (R : ℝ))))) := by ring
    _ ≤ (R : ℝ) ^ e * (4 * exp (-3)) := by gcongr
    _ < (R : ℝ) ^ e * 1 := mul_lt_mul_of_pos_left h4 (pow_pos hRpos e)
    _ = (R : ℝ) ^ e := mul_one _

def Hs (G : SimpleGraph (Fin n)) (i : ℕ) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ i ≤ u.val ∧ i ≤ v.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma exists_sub_chi (G : SimpleGraph (Fin n)) (k : ℕ) (hk : 2 ≤ k) (hG : (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.chromaticNumber = k := by
  have hstep : ∀ i, (Hs G i).chromaticNumber ≤ (Hs G (i + 1)).chromaticNumber + 1 := fun i => by
    have hfin : (Hs G (i + 1)).chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) SimpleGraph.chromaticNumber_le_card
    set a := (Hs G (i + 1)).chromaticNumber.toNat
    obtain ⟨C⟩ := (Hs G (i + 1)).colorable_chromaticNumber_of_fintype
    have h1 : (Hs G i).chromaticNumber ≤ ((a + 1 : ℕ) : ℕ∞) := SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk
      (fun v => if v.val = i then Fin.last a else (C v).castSucc) fun {u v} huv => by
        have hne := (Hs G i).ne_of_adj huv
        by_cases hu : u.val = i <;> by_cases hv : v.val = i
        · exact absurd (Fin.ext (hu.trans hv.symm)) hne
        · simp only [hu, hv, if_true, if_false]; exact (Fin.castSucc_lt_last _).ne'
        · simp only [hu, hv, if_true, if_false]; exact (Fin.castSucc_lt_last _).ne
        · simp only [hu, hv, if_false]; exact fun heq => C.valid ⟨huv.1, by have := huv.2.1; omega, by have := huv.2.2; omega⟩ (Fin.castSucc_injective _ heq)⟩
    rw [← ENat.coe_toNat hfin]; simpa using h1
  have hlast : (Hs G n).chromaticNumber < k := lt_of_le_of_lt (SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u _} h => by have := h.2.1; have := u.isLt; omega⟩) (by exact_mod_cast (by omega : 1 < k))
  have ivt : ∀ N, (k : ℕ∞) ≤ (Hs G 0).chromaticNumber → (Hs G N).chromaticNumber < k → ∃ i, (Hs G i).chromaticNumber = k := fun N => by
    induction N with
    | zero => intro h1 h2; exact absurd h1 (not_le.2 h2)
    | succ N ih => intro h1 h2; by_cases hN : (Hs G N).chromaticNumber < k; exact ih h1 hN; push_neg at hN; exact ⟨N, le_antisymm ((hstep N).trans (Order.add_one_le_of_lt h2)) hN⟩
  obtain ⟨i, hi⟩ := ivt n (by rwa [show Hs G 0 = G by ext u v; simp [Hs]]) hlast
  exact ⟨Hs G i, fun _ _ h => h.1, hi⟩

lemma core (k n m : ℕ) (hk : 4 ≤ k) (hn : 12 * k ≤ n) (hn2 : 12 * (k - 1) ^ 2 ≤ n)
    (hm : 1 ≤ m) (hE : 4 * m * (24 * (k - 1) ^ 2) ^ m ≤ n) : m ≤ Erdos626.g k n := by
  set q := 2 * (k - 1); set s := n / q; set R := n / (3 * q ^ 2)
  have hQ : 0 < 3 * q ^ 2 := by
    have : 0 < q := by omega
    positivity
  have hnQ : 3 * q ^ 2 ≤ n := by
    have : 3 * q ^ 2 = 12 * (k - 1) ^ 2 := by dsimp [q]; ring
    omega
  have hR : 0 < R := Nat.div_pos hnQ hQ
  have h1 : 3 * q ^ 2 * R ≤ n := Nat.mul_div_le n _
  have h1' : n < 3 * q ^ 2 * R + 3 * q ^ 2 := by
    have e1 : 3 * q ^ 2 * R + n % (3 * q ^ 2) = n := Nat.div_add_mod n _
    have e2 := Nat.mod_lt n hQ
    linarith
  have hE6 : n ≤ 24 * (k - 1) ^ 2 * R := by rw [show 24 * (k - 1) ^ 2 = 6 * q ^ 2 by dsimp [q]; ring]; nlinarith
  have h2 : q * s ≤ n := Nat.mul_div_le n q
  have h2' : n < q * s + q := by
    have e1 : q * s + n % q = n := Nat.div_add_mod n q
    have e2 := Nat.mod_lt n (by omega : 0 < q)
    linarith
  have hcyc : ∀ j ∈ range (m - 2), 4 * m * n ^ (j + 3) ≤ n * R ^ (j + 3) := fun j hj => by
    rw [mem_range] at hj
    have : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc 4 * m * n ^ (j + 3) ≤ 4 * m * (24 * (k - 1) ^ 2 * R) ^ (j + 3) := by gcongr
      _ = 4 * m * (24 * (k - 1) ^ 2) ^ (j + 3) * R ^ (j + 3) := by ring
      _ ≤ 4 * m * (24 * (k - 1) ^ 2) ^ m * R ^ (j + 3) := by gcongr; all_goals omega
      _ ≤ n * R ^ (j + 3) := by gcongr
  have hsq : R * (2 * n + 6) ≤ s ^ 2 := by
    have h3 : n * (2 * n + 6) ≤ 3 * (q * s) ^ 2 := by
      have hz : ((n : ℤ) - q) ≤ (q : ℤ) * s := by push_cast at h2' ⊢; linarith
      have hz0 : (0 : ℤ) ≤ (n : ℤ) - q := by
        have : (q : ℤ) ≤ n := by exact_mod_cast (by omega : q ≤ n)
        linarith
      have hn' : (12 : ℤ) * k ≤ n := by exact_mod_cast hn
      have hq' : (q : ℤ) = 2 * ((k : ℤ) - 1) := by
        have : (q : ℤ) + 2 = 2 * k := by exact_mod_cast (by omega : q + 2 = 2 * k)
        linarith
      have := pow_le_pow_left₀ hz0 hz 2
      exact_mod_cast (by nlinarith : (n : ℤ) * (2 * n + 6) ≤ 3 * ((q : ℤ) * s) ^ 2)
    exact Nat.le_of_mul_le_mul_left (calc 3 * q ^ 2 * (R * (2 * n + 6)) = (3 * q ^ 2 * R) * (2 * n + 6) := by ring
      _ ≤ n * (2 * n + 6) := by gcongr
      _ ≤ 3 * (q * s) ^ 2 := h3
      _ = 3 * q ^ 2 * s ^ 2 := by ring) hQ
  obtain ⟨c, ⟨G, hgirth, hχ⟩, hcn⟩ := big (n := n) (R := R) (by omega) hR m (s + 1) hm hcyc (numB2 n R (s + 1) hR (Nat.le_add_left 1 s) (by simpa using hsq))
  simp only [Nat.add_sub_cancel] at hcn
  have hck : k ≤ c := by
    have : 2 * ((k - 1) * s) < 2 * (c * s) := by calc 2 * ((k - 1) * s) = q * s := by dsimp [q]; ring
      _ < 2 * (c * s) := by omega
    have := Nat.lt_of_mul_lt_mul_right (by omega : (k - 1) * s < c * s); omega
  obtain ⟨H, hHG, hHχ⟩ := exists_sub_chi G k (by omega) (by rw [hχ]; exact_mod_cast hck)
  have hbdd : BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth} := ⟨n, by
    rintro m' ⟨G', hχ', hm'⟩
    have hac : ¬ G'.IsAcyclic := fun hA => by
      have := hA.chromaticNumber_le_two; rw [hχ'] at this
      have : k ≤ 2 := by exact_mod_cast this
      omega
    obtain ⟨_, w, hw, hl⟩ := SimpleGraph.exists_egirth_eq_length.2 hac; rw [hl] at hm'
    have h1 : m' < w.length := by exact_mod_cast hm'
    cases w with
    | nil => exact absurd hw Walk.IsCycle.not_of_nil
    | cons h p => have := ((Walk.cons_isCycle_iff p h).1 hw).1.length_lt; simp only [Fintype.card_fin] at this; simp only [Walk.length_cons] at h1; omega⟩
  exact le_csSup hbdd ⟨H, hHχ, lt_of_lt_of_le hgirth (SimpleGraph.egirth_anti hHG)⟩

end OMA.E626

open Filter Real in
theorem OMA.solution : type_of% @Erdos626.erdos_626.variants.kostochka := by
  intro k hk ε hε
  set Eₙ : ℕ := 24 * (k - 1) ^ 2
  have hE1 : 1 ≤ Eₙ := by have : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
  set E : ℝ := (Eₙ : ℝ); have hE1r : (1 : ℝ) ≤ E := by dsimp [E]; exact_mod_cast hE1
  set L := log k; have hL0 : 0 < L := log_pos (by exact_mod_cast (by omega : 1 < k))
  have hElt : Eₙ < k ^ 4 := by
    rcases Nat.eq_or_lt_of_le hk with rfl | h
    · norm_num [Eₙ]
    · have := Nat.pow_lt_pow_left (by omega : k - 1 < k) (by norm_num : 2 ≠ 0)
      have : 25 ≤ k ^ 2 := by nlinarith
      calc Eₙ < 24 * k ^ 2 := by omega
        _ < k ^ 2 * k ^ 2 := by nlinarith
        _ = k ^ 4 := by ring
  have hEk : log E < 4 * L := by have := log_lt_log (by linarith) (by dsimp [E]; exact_mod_cast hElt : E < (k : ℝ) ^ 4); rwa [log_pow] at this
  set θ := log E / (4 * L); have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 hEk
  have hB : ∀ᶠ x : ℝ in atTop, log x ≤ L * x ^ (1 - θ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by linarith : 0 < 1 - θ)).bound hL0, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rwa [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hx1), abs_of_nonneg (rpow_nonneg (by linarith) _)] at hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hB, tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop (1 / ε)),
    eventually_ge_atTop (12 * k + 12 * (k - 1) ^ 2 + k ^ 4)] with n hBn hCn hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by have := Nat.one_le_pow 4 k (by omega); omega : 0 < n)
  set x := log n / (4 * L)
  have hlogn : 4 * L ≤ log n := by have := log_le_log (by positivity) (by exact_mod_cast (by omega : k ^ 4 ≤ n) : (k : ℝ) ^ 4 ≤ n); rwa [log_pow] at this
  have hx1 : 1 ≤ x := (le_div_iff₀ (by linarith)).2 (by linarith)
  set m := ⌊x⌋₊; have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx1)
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith); have hxm : x < m + 1 := Nat.lt_floor_add_one x
  have hEm : 4 * m * Eₙ ^ m ≤ n := by
    have hpow : E ^ m ≤ (n : ℝ) ^ θ := by
      rw [← rpow_natCast]
      calc E ^ (m : ℝ) ≤ E ^ x := rpow_le_rpow_of_exponent_le hE1r hmx
        _ = (n : ℝ) ^ θ := by rw [rpow_def_of_pos (by linarith), rpow_def_of_pos hnr]; congr 1; dsimp [x, θ]; ring
    have h4m : 4 * (m : ℝ) ≤ (n : ℝ) ^ (1 - θ) := by
      have : 4 * x = log n / L := by dsimp [x]; field_simp
      have : log n / L ≤ (n : ℝ) ^ (1 - θ) := (div_le_iff₀ hL0).2 (by linarith)
      linarith
    have hfin : (4 * m * Eₙ ^ m : ℝ) ≤ n :=
      calc (4 * m * Eₙ ^ m : ℝ) = 4 * (m : ℝ) * E ^ m := rfl
        _ ≤ (n : ℝ) ^ (1 - θ) * (n : ℝ) ^ θ := mul_le_mul h4m hpow (by positivity) (by positivity)
        _ = n := by rw [← rpow_add hnr]; simp
    exact_mod_cast hfin
  have hgr : (m : ℝ) ≤ Erdos626.g k n := by exact_mod_cast OMA.E626.core k n m hk (by omega) (by omega) hm1 hEm
  have hεl : 1 ≤ ε * log n := by rw [div_le_iff₀ hε] at hCn; linarith
  calc (1 / (4 * log k) - ε) * log n = x - ε * log n := by dsimp [x, L]; ring
    _ ≤ m := by linarith
    _ ≤ Erdos626.g k n := hgr
