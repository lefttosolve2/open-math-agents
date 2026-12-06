import FormalConjectures.ErdosProblems.«626»

namespace OMA.E626
open SimpleGraph Finset Filter
open scoped Classical

def key {n : ℕ} (u v : Fin n) : Fin n × Fin n := (min u v, max u v)
def Gr {n R : ℕ} (g : Fin n × Fin n → Fin R) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => (g (key u v)).val = 0
noncomputable def T {n R : ℕ} (g : Fin n × Fin n → Fin R) (j : ℕ) : Finset (Fin (j + 3) → Fin n) :=
  univ.filter fun x => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))
noncomputable def D {n R : ℕ} (g : Fin n × Fin n → Fin R) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun v => ∃ w : (Gr g).Walk v v, w.IsCycle ∧ w.length ≤ m
def I {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 < p.2

lemma Gr_adj {n R : ℕ} {g : Fin n × Fin n → Fin R} {u v : Fin n} : (Gr g).Adj u v ↔ u ≠ v ∧ (g (key u v)).val = 0 := by
  simp only [Gr, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.elim id fun h' => by rwa [show key v u = key u v by simp [key, min_comm, max_comm]] at h'⟩, fun ⟨h, h'⟩ => ⟨h, Or.inl h'⟩⟩

lemma card_constr {n R : ℕ} (E : Finset (Fin n × Fin n)) (A : Finset (Fin R)) :
    (univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ A).card * R ^ E.card = A.card ^ E.card * R ^ (n * n) := by
  have hset : univ.filter (fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ A) = Fintype.piFinset fun p => if p ∈ E then A else univ := by
    ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h p => by split_ifs with hp; exact h p hp; exact mem_univ _, fun h p hp => by have := h p; rwa [if_pos hp] at this⟩
  rw [hset, Fintype.card_piFinset]
  simp_rw [show ∀ p : Fin n × Fin n, ((if p ∈ E then A else univ) : Finset (Fin R)).card = if p ∈ E then A.card else R from fun p => by split_ifs <;> simp]
  rw [prod_ite, prod_const, prod_const]
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n))) (· ∈ E)
  have h2 : (univ.filter fun p : Fin n × Fin n => p ∈ E) = E := by ext; simp
  rw [h2] at h1 ⊢; rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  rw [mul_assoc, ← pow_add]; congr 2; omega

lemma exists_good {n R : ℕ} (hn : 0 < n) (hR : 0 < R) (m t : ℕ) (hm : 1 ≤ m)
    (hcyc : ∀ j ∈ range (m - 2), 4 * m * n ^ (j + 3) ≤ n * R ^ (j + 3))
    (hind : 4 * n.choose t * (R - 1) ^ ((t * t - t) / 2) < R ^ ((t * t - t) / 2)) :
    ∃ g : Fin n × Fin n → Fin R, n > 2 * (D g m).card ∧
      ∀ S : Finset (Fin n), S.card = t → ¬ ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0 := by
  set N := n * n; set e := (t * t - t) / 2 with he
  have hsumT (j : ℕ) : (∑ g : Fin n × Fin n → Fin R, (T g j).card) * R ^ (j + 3) ≤ n ^ (j + 3) * R ^ N := by
    have hsw : ∑ g : Fin n × Fin n → Fin R, (T g j).card = ∑ x : Fin (j + 3) → Fin n, (univ.filter fun g : Fin n × Fin n → Fin R => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))).card := by
      simp only [T, card_filter]; convert sum_comm
    rw [hsw, sum_mul]
    refine (sum_le_sum (g := fun _ => R ^ N) fun x _ => ?_).trans_eq (by simp [N])
    by_cases hx : Function.Injective x
    · set E := univ.image fun k => key (x k) (x (k + 1))
      have hkinj : Function.Injective fun k => key (x k) (x (k + 1)) := fun k k' h => by
        simp only [key, Prod.mk.injEq] at h
        have hke : (x k = x k' ∧ x (k + 1) = x (k' + 1)) ∨ (x k = x (k' + 1) ∧ x (k + 1) = x k') := by
          rcases le_total (x k) (x (k + 1)) with h1 | h1 <;> rcases le_total (x k') (x (k' + 1)) with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2] at h; exact Or.inl h
          · rw [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2] at h; exact Or.inr h
          · rw [min_eq_right h1, min_eq_left h2, max_eq_left h1, max_eq_right h2] at h; exact Or.inr ⟨h.2, h.1⟩
          · rw [min_eq_right h1, min_eq_right h2, max_eq_left h1, max_eq_left h2] at h; exact Or.inl ⟨h.2, h.1⟩
        rcases hke with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hx h1
        · have e1 := congrArg Fin.val (hx h1); have e2 := congrArg Fin.val (hx h2)
          rw [Fin.val_add_one] at e1 e2; have := k.isLt; have := k'.isLt
          split_ifs at e1 e2 with c1 c2 c2 <;> simp only [Fin.ext_iff, Fin.val_last] at c1 c2 <;> omega
      have hEc : E.card = j + 3 := by rw [card_image_of_injective _ hkinj]; simp
      have hsub : univ.filter (fun g : Fin n × Fin n → Fin R => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))) ⊆
          univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ univ.filter fun r : Fin R => r.val = 0 := fun g hg => by
        simp only [mem_filter, mem_univ, true_and] at hg ⊢
        intro p hp; obtain ⟨k, _, rfl⟩ := mem_image.1 hp; exact (Gr_adj.1 (hg.2 k)).2
      have hA : (univ.filter fun r : Fin R => r.val = 0).card ≤ 1 := card_le_one.2 fun a ha b hb => Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
      have hc := card_constr (R := R) E (univ.filter fun r : Fin R => r.val = 0); rw [hEc] at hc
      exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (hc.trans_le ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA _)).trans_eq (by simp [N])))
    · rw [show univ.filter (fun g : Fin n × Fin n → Fin R => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))) = ∅ by ext; simp [hx]]; simp
  have hDle (g : Fin n × Fin n → Fin R) : (D g m).card ≤ ∑ j ∈ range (m - 2), (T g j).card := by
    have hsub : D g m ⊆ (range (m - 2)).biUnion fun j => (T g j).image fun x => x 0 := fun v hv => by
      obtain ⟨w, hc, hl⟩ := (mem_filter.1 hv).2; have hL3 := hc.three_le_length
      set j := w.length - 3; let x : Fin (j + 3) → Fin n := fun k => w.getVert k.val
      refine mem_biUnion.2 ⟨j, mem_range.2 (by omega), mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, fun a b hab => Fin.ext <|
        hc.getVert_injOn' (by have := a.isLt; simp only [Set.mem_setOf_eq]; omega) (by have := b.isLt; simp only [Set.mem_setOf_eq]; omega) hab, fun k => ?_⟩, by simp [x]⟩⟩
      by_cases hk : k = Fin.last (j + 2)
      · have h1 : (k + 1 : Fin (j + 3)) = 0 := by rw [hk]; exact Fin.last_add_one _
        have h3 : (k : ℕ) = w.length - 1 := by rw [hk]; simp; omega
        have := w.adj_getVert_succ (i := w.length - 1) (by omega)
        rw [show w.length - 1 + 1 = w.length by omega] at this
        simpa only [x, h1, Fin.val_zero, Walk.getVert_zero, Walk.getVert_length, h3] using this
      · have h1 : ((k + 1 : Fin (j + 3)) : ℕ) = k + 1 := by rw [Fin.val_add_one, if_neg hk]
        have := w.adj_getVert_succ (i := k) (by have := k.isLt; omega)
        simpa only [x, h1] using this
    exact ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)
  have hX (j : ℕ) (hj : j ∈ range (m - 2)) : 4 * m * ∑ g : Fin n × Fin n → Fin R, (T g j).card ≤ n * R ^ N :=
    Nat.le_of_mul_le_mul_right (calc
      4 * m * (∑ g : Fin n × Fin n → Fin R, (T g j).card) * R ^ (j + 3) = 4 * m * ((∑ g : Fin n × Fin n → Fin R, (T g j).card) * R ^ (j + 3)) := by ring
      _ ≤ 4 * m * (n ^ (j + 3) * R ^ N) := Nat.mul_le_mul_left _ (hsumT j)
      _ = 4 * m * n ^ (j + 3) * R ^ N := by ring
      _ ≤ n * R ^ (j + 3) * R ^ N := Nat.mul_le_mul_right _ (hcyc j hj)
      _ = n * R ^ N * R ^ (j + 3) := by ring) (pow_pos hR _)
  have hsumD : 4 * ∑ g : Fin n × Fin n → Fin R, (D g m).card ≤ n * R ^ N := by
    have h1 : ∑ g : Fin n × Fin n → Fin R, (D g m).card ≤ ∑ j ∈ range (m - 2), ∑ g : Fin n × Fin n → Fin R, (T g j).card := by
      rw [sum_comm]; exact sum_le_sum fun g _ => hDle g
    have h2 : m * (4 * ∑ j ∈ range (m - 2), ∑ g : Fin n × Fin n → Fin R, (T g j).card) ≤ m * (n * R ^ N) := by
      rw [mul_sum, mul_sum]
      exact (sum_le_sum fun j hj => by have := hX j hj; linarith).trans <| (by simp : ∑ _j ∈ range (m - 2), n * R ^ N = (m - 2) * (n * R ^ N)).trans_le (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    have := Nat.le_of_mul_le_mul_left h2 (by omega); omega
  set bad1 := univ.filter fun g : Fin n × Fin n → Fin R => n ≤ 2 * (D g m).card
  have hb1 : 2 * bad1.card ≤ R ^ N := Nat.le_of_mul_le_mul_left (by
    have h1 : n * bad1.card ≤ ∑ g ∈ bad1, 2 * (D g m).card := by rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun g hg => (mem_filter.1 hg).2
    have h2 : ∑ g ∈ bad1, 2 * (D g m).card ≤ 2 * ∑ g : Fin n × Fin n → Fin R, (D g m).card := (sum_le_sum_of_subset (subset_univ _)).trans_eq (mul_sum ..).symm
    have : n * (2 * bad1.card) = 2 * (n * bad1.card) := by ring
    omega) hn
  set bad2 := univ.filter fun g : Fin n × Fin n → Fin R => ∃ S ∈ powersetCard t (univ : Finset (Fin n)), ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0
  have hb2 : 4 * bad2.card < R ^ N := by
    have hsub : bad2 ⊆ (powersetCard t (univ : Finset (Fin n))).biUnion fun S => univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0 :=
      fun g hg => by obtain ⟨S, hS, hp⟩ := (mem_filter.1 hg).2; exact mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    have hnz : (univ.filter fun r : Fin R => r.val ≠ 0).card = R - 1 := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin R))) fun r : Fin R => r.val = 0
      rw [show (univ.filter fun r : Fin R => r.val = 0) = {⟨0, hR⟩} by ext r; simp [Fin.ext_iff], card_singleton, card_univ, Fintype.card_fin] at h1
      simp only [ne_eq]; omega
    have heach (S : Finset (Fin n)) (hS : S ∈ powersetCard t (univ : Finset (Fin n))) :
        (univ.filter fun g : Fin n × Fin n → Fin R => ∀ p ∈ I S, g p ∈ univ.filter fun r : Fin R => r.val ≠ 0).card * R ^ e = (R - 1) ^ e * R ^ N := by
      have h2I : 2 * (I S).card = S.card * S.card - S.card := by
        rw [← offDiag_card]
        have hsp : S.offDiag = I S ∪ (S ×ˢ S).filter fun p => p.2 < p.1 := by
          ext ⟨a, b⟩; simp only [mem_offDiag, I, mem_union, mem_filter, mem_product]
          exact ⟨fun ⟨ha, hb, hab⟩ => (lt_or_gt_of_ne hab).imp (fun h => ⟨⟨ha, hb⟩, h⟩) (fun h => ⟨⟨ha, hb⟩, h⟩),
            fun h => h.elim (fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, h.ne⟩) (fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, h.ne'⟩)⟩
        have hdj : Disjoint (I S) ((S ×ˢ S).filter fun p => p.2 < p.1) := disjoint_left.2 fun _ h1 h2 => lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
        have hsw : ((S ×ˢ S).filter fun p => p.2 < p.1).card = (I S).card := card_bij (fun p _ => (p.2, p.1))
          (fun ⟨a, b⟩ h => by simp only [I, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
          (fun ⟨a, b⟩ h => ⟨(b, a), by simp only [I, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩)
        rw [hsp, card_union_of_disjoint hdj, hsw]; ring
      have hIc : (I S).card = e := by rw [(mem_powersetCard.1 hS).2] at h2I; rw [he]; omega
      have := card_constr (R := R) (I S) (univ.filter fun r : Fin R => r.val ≠ 0); rwa [hnz, hIc] at this
    have h1 : bad2.card * R ^ e ≤ n.choose t * ((R - 1) ^ e * R ^ N) :=
      (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans_eq <| by rw [sum_mul, sum_congr rfl heach]; simp
    exact Nat.lt_of_mul_lt_mul_right <| calc
      4 * bad2.card * R ^ e = 4 * (bad2.card * R ^ e) := by ring
      _ ≤ 4 * (n.choose t * ((R - 1) ^ e * R ^ N)) := Nat.mul_le_mul_left _ h1
      _ = 4 * n.choose t * (R - 1) ^ e * R ^ N := by ring
      _ < R ^ e * R ^ N := Nat.mul_lt_mul_of_pos_right hind (pow_pos hR _)
      _ = R ^ N * R ^ e := by ring
  have hlt : (bad1 ∪ bad2).card < (univ : Finset (Fin n × Fin n → Fin R)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_prod]; simp only [Fintype.card_fin]; change _ < R ^ N; have := card_union_le bad1 bad2; omega
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨g, by_contra fun h => hg (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega⟩)),
    fun S hS hp => hg (mem_union_right _ (mem_filter.2 ⟨mem_univ _, S, mem_powersetCard.2 ⟨subset_univ _, hS⟩, hp⟩))⟩

end OMA.E626

open OMA.E626 SimpleGraph Finset Filter
open scoped Classical

theorem OMA.solution : type_of% @Erdos626.erdos_626.variants.h_lower := ⟨1 / 2, by norm_num, fun m hm ε hε => by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * (m : ℝ)),
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (20 : ℝ),
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hr).bound (by norm_num : (0 : ℝ) < 1 / 20)),
    eventually_ge_atTop 1] with n h1 h2a h2b hn
  change 4 * (m : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) at h1; change (20 : ℝ) ≤ (n : ℝ) ^ (1 / (4 * (m : ℝ))) at h2a
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (1 / (4 * (m : ℝ))))] at h2b
  have h2 : 10 * (Real.log n + 1) ≤ (n : ℝ) ^ (1 / (4 * (m : ℝ))) := by linarith
  have hθ1 : 3 / (4 * (m : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  set a := (n : ℝ) ^ (1 - 3 / (4 * (m : ℝ)))
  have ha1 : 1 ≤ a := Real.one_le_rpow hx1 (by linarith)
  set R := ⌈a⌉₊; have hR : 0 < R := Nat.ceil_pos.2 (by linarith)
  have hRa : a ≤ R := Nat.le_ceil a; have hRa2 : (R : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set t := ⌈2 * (R : ℝ) * (Real.log n + 1)⌉₊ + 1
  have htc : (t : ℝ) - 1 = (⌈2 * (R : ℝ) * (Real.log n + 1)⌉₊ : ℝ) := by simp [t]
  have htlo : 2 * (R : ℝ) * (Real.log n + 1) ≤ (t : ℝ) - 1 := htc ▸ Nat.le_ceil _
  have hthi : (t : ℝ) - 1 < 2 * R * (Real.log n + 1) + 1 := htc ▸ Nat.ceil_lt_add_one (by positivity)
  have ht3 : 3 ≤ t := by have : 1 < ⌈2 * (R : ℝ) * (Real.log n + 1)⌉₊ := Nat.lt_ceil.2 (by push_cast; nlinarith); omega
  have hcyc : ∀ j ∈ range (m - 2), 4 * m * n ^ (j + 3) ≤ n * R ^ (j + 3) := fun j hj => by
    have hjm : j + 3 ≤ m := by have := mem_range.1 hj; omega
    set b := (n : ℝ) ^ (3 / (4 * (m : ℝ)))
    have hbm : b ^ m = (n : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; field_simp
    have hba : b * a = n := by rw [← Real.rpow_add hx0]; simp
    have hx34 : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = n := by rw [← Real.rpow_add hx0]; norm_num
    have e1 : (n : ℝ) ^ (j + 3) = b ^ (j + 3) * a ^ (j + 3) := by rw [← mul_pow, hba]
    have e2 : b ^ (j + 3) ≤ b ^ m := pow_le_pow_right₀ (Real.one_le_rpow hx1 (by positivity)) hjm
    have e3 : a ^ (j + 3) ≤ (R : ℝ) ^ (j + 3) := pow_le_pow_left₀ (by positivity) hRa _
    have e4 : 4 * (m : ℝ) * b ^ m ≤ n := by rw [hbm]; nlinarith [Real.rpow_nonneg hx0.le (3 / 4 : ℝ)]
    have key : 4 * (m : ℝ) * (n : ℝ) ^ (j + 3) ≤ (n : ℝ) * (R : ℝ) ^ (j + 3) := calc
      _ = 4 * (m : ℝ) * b ^ (j + 3) * a ^ (j + 3) := by rw [e1]; ring
      _ ≤ 4 * (m : ℝ) * b ^ m * a ^ (j + 3) := by gcongr
      _ ≤ (n : ℝ) * a ^ (j + 3) := by gcongr
      _ ≤ (n : ℝ) * (R : ℝ) ^ (j + 3) := by gcongr
    exact_mod_cast (by push_cast; exact key : ((4 * m * n ^ (j + 3) : ℕ) : ℝ) ≤ ((n * R ^ (j + 3) : ℕ) : ℝ))
  have hind : 4 * n.choose t * (R - 1) ^ ((t * t - t) / 2) < R ^ ((t * t - t) / 2) := by
    set e := (t * t - t) / 2
    have he2 : 2 * e = t * t - t := Nat.two_mul_div_two_of_even (by simpa [Nat.mul_sub_one] using Nat.even_mul_pred_self t)
    have heR : 2 * (e : ℝ) = (t : ℝ) * t - t := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) he2; simp only [Nat.cast_mul, Nat.cast_ofNat] at h; rw [h, Nat.cast_sub (Nat.le_mul_self t)]; push_cast; ring
    have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht3
    have hRpos : (0 : ℝ) < R := by linarith
    have heR2 : (t : ℝ) * (Real.log n + 1) ≤ e / R := (le_div_iff₀ hRpos).2 (by nlinarith)
    suffices h : 4 * (n.choose t : ℝ) * ((R : ℝ) - 1) ^ e < (R : ℝ) ^ e by
      rw [← show ((R - 1 : ℕ) : ℝ) = R - 1 by rw [Nat.cast_sub hR]; simp] at h; exact_mod_cast h
    have hch : (n.choose t : ℝ) ≤ Real.exp (t * Real.log n) := (show (n.choose t : ℝ) ≤ (n : ℝ) ^ t by exact_mod_cast Nat.choose_le_pow n t).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log hx0])
    have hb0 : 0 ≤ 1 - 1 / (R : ℝ) := sub_nonneg.2 ((div_le_one hRpos).2 hR1)
    have hpow : (1 - 1 / (R : ℝ)) ^ e ≤ Real.exp (-(e / (R : ℝ))) := calc
      (1 - 1 / (R : ℝ)) ^ e ≤ Real.exp (-(1 / (R : ℝ))) ^ e := pow_le_pow_left₀ hb0 (by linarith [Real.add_one_le_exp (-(1 / (R : ℝ)))]) e
      _ = Real.exp (-(e / (R : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (t * Real.log n) * Real.exp (-(e / (R : ℝ))) ≤ Real.exp (-3) := by rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    have h4 : 4 * Real.exp (-3) < 1 := by rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 3)]; linarith [Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)]
    rw [show (R : ℝ) - 1 = R * (1 - 1 / R) by field_simp, mul_pow]
    calc 4 * (n.choose t : ℝ) * ((R : ℝ) ^ e * (1 - 1 / (R : ℝ)) ^ e) ≤ 4 * Real.exp (t * Real.log n) * ((R : ℝ) ^ e * Real.exp (-(e / (R : ℝ)))) := by gcongr
      _ = (R : ℝ) ^ e * (4 * (Real.exp (t * Real.log n) * Real.exp (-(e / (R : ℝ))))) := by ring
      _ ≤ (R : ℝ) ^ e * (4 * Real.exp (-3)) := by gcongr
      _ < (R : ℝ) ^ e * 1 := mul_lt_mul_of_pos_left h4 (pow_pos hRpos e)
      _ = (R : ℝ) ^ e := mul_one _
  obtain ⟨g, hD, hI⟩ := exists_good (by omega) hR m t hm hcyc hind
  set Dg := D g m
  let G' : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => (Gr g).Adj u v ∧ u ∉ Dg ∧ v ∉ Dg
  have hG' (u v : Fin n) : G'.Adj u v ↔ (Gr g).Adj u v ∧ u ∉ Dg ∧ v ∉ Dg := by
    simp only [G', SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨_, h⟩ => h.elim id fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.ne, Or.inl h⟩⟩
  have hgirth : (m : ℕ∞) < G'.egirth := by
    rw [← ENat.add_one_le_iff (ENat.coe_ne_top m), SimpleGraph.le_egirth]; intro u w hw; by_contra hlt
    have hL : w.length ≤ m := by_contra fun h => hlt (by exact_mod_cast (show m + 1 ≤ w.length by omega))
    have hadj := w.adj_getVert_succ (i := 0) (by have := hw.three_le_length; omega); rw [Walk.getVert_zero] at hadj
    exact ((hG' ..).1 hadj).2.1 (mem_filter.2 ⟨mem_univ _, w.mapLe fun _ _ h => ((hG' ..).1 h).1, hw.mapLe _, by rw [Walk.length_mapLe]; exact hL⟩)
  have hfin : G'.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) SimpleGraph.chromaticNumber_le_card
  set c := G'.chromaticNumber.toNat; obtain ⟨C⟩ := G'.colorable_chromaticNumber_of_fintype
  set K := (univ : Finset (Fin n)) \ Dg
  have hKc : K.card = n - Dg.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hclass (i : Fin c) : (K.filter fun v => C v = i).card ≤ t - 1 := by
    by_contra hcon
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show t ≤ (K.filter fun v => C v = i).card by omega)
    refine hI S hSc fun ⟨u, v⟩ hp => ?_
    simp only [I, mem_filter, mem_product] at hp; have hu := hS hp.1.1; have hv := hS hp.1.2
    simp only [K, mem_filter, Finset.mem_sdiff, mem_univ, true_and] at hu hv
    refine mem_filter.2 ⟨mem_univ _, fun h0 => C.valid ((hG' u v).2 ⟨Gr_adj.2 ⟨hp.2.ne, ?_⟩, hu.1, hv.1⟩) (hu.2.trans hv.2.symm)⟩
    rwa [show key u v = (u, v) by simp [key, min_eq_left hp.2.le, max_eq_right hp.2.le]]
  have hKle : K.card ≤ c * (t - 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun v => C v) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    exact (sum_le_sum fun i _ => hclass i).trans_eq (by simp)
  have hc : n < 2 * (c * (t - 1)) := by omega
  have hpc : (n : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ c := by
    set p := (n : ℝ) ^ (1 / (2 * (m : ℝ))); set q := (n : ℝ) ^ (1 / (4 * (m : ℝ)))
    have hpaq : p * a * q = n := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, show 1 / (2 * (m : ℝ)) + (1 - 3 / (4 * (m : ℝ))) + 1 / (4 * (m : ℝ)) = 1 by field_simp; ring, Real.rpow_one]
    have hcast : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hcR : (n : ℝ) < 2 * (c * ((t : ℝ) - 1)) := by rw [← hcast]; exact_mod_cast hc
    have ht0 : (0 : ℝ) ≤ (t : ℝ) - 1 := by rw [← hcast]; positivity
    have htb : (t : ℝ) - 1 ≤ 5 * a * (Real.log n + 1) := by
      have : 2 * (R : ℝ) * (Real.log n + 1) ≤ 2 * (a + 1) * (Real.log n + 1) := by gcongr
      nlinarith
    by_contra! hlt
    have h3 : 2 * ((c : ℝ) * ((t : ℝ) - 1)) ≤ 2 * (p * (5 * a * (Real.log n + 1))) := by gcongr
    have h6 : p * a * (10 * (Real.log n + 1)) ≤ p * a * q := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hbdd : BddAbove {c' : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c'} :=
    ⟨n, fun c' ⟨G', _, hG'⟩ => by have := G'.chromaticNumber_le_card; rw [hG', Fintype.card_fin] at this; exact_mod_cast this⟩
  have hch : c ≤ Erdos626.h m n := le_csSup hbdd ⟨G', hgirth, (ENat.coe_toNat hfin).symm⟩
  have hexp : (1 / 2 : ℝ) / m - ε ≤ 1 / (2 * (m : ℝ)) := by
    have : (1 / 2 : ℝ) / m = 1 / (2 * (m : ℝ)) := by field_simp
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hx1 hexp).trans (hpc.trans (by exact_mod_cast hch))⟩
