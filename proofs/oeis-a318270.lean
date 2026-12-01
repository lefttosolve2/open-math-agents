import OMAStatements.S_oeis_a318270

namespace OMA.L318270

open Finset Polynomial

section gen
variable {α : Type*} [Fintype α] [DecidableEq α]

def Inv (t : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun f => ∀ x, f (f x) = x ∧ (f x = x ↔ x ∉ t)

lemma mem_Inv {t : Finset α} {f : Equiv.Perm α} :
    f ∈ Inv t ↔ ∀ x, f (f x) = x ∧ (f x = x ↔ x ∉ t) := by simp [Inv]

lemma Inv_mem {t : Finset α} {f : Equiv.Perm α} (hf : f ∈ Inv t) {x : α} (hx : x ∈ t) :
    f x ∈ t ∧ f x ≠ x := by
  rw [mem_Inv] at hf
  have h1 : f x ≠ x := fun h => (hf x).2.1 h hx
  exact ⟨by by_contra h; exact h1 (by simpa [(hf x).1] using ((hf (f x)).2.2 h).symm), h1⟩

lemma sum_fiber {M : Type*} [AddCommMonoid M] {t : Finset α} {v w : α} (hv : v ∈ t)
    (hw : w ∈ t) (hvw : v ≠ w) (F : Equiv.Perm α → M) :
    ∑ f ∈ (Inv t).filter (fun f => f v = w), F f =
      ∑ g ∈ Inv ((t.erase v).erase w), F (Equiv.swap v w * g) := by
  symm
  refine sum_nbij' (fun g => Equiv.swap v w * g) (fun f => Equiv.swap v w * f) ?_ ?_
    (fun _ _ => by simp [Equiv.swap_mul_self_mul]) (fun _ _ => by simp [Equiv.swap_mul_self_mul]) fun _ _ => rfl
  · intro g hg
    rw [mem_Inv] at hg
    have gv : g v = v := (hg v).2.2 (by simp)
    have gw : g w = w := (hg w).2.2 (by simp)
    refine mem_filter.2 ⟨mem_Inv.2 fun x => ?_, by simp [gv]⟩
    by_cases hxv : x = v
    · subst hxv; simp [gv, gw, Equiv.swap_apply_left, Equiv.swap_apply_right, hvw.symm, hv]
    by_cases hxw : x = w
    · subst hxw; simp [gv, gw, Equiv.swap_apply_left, Equiv.swap_apply_right, hvw, hw]
    have h1 : g x ≠ v := fun h => hxv (by rw [← (hg x).1, h, gv])
    have h2 : g x ≠ w := fun h => hxw (by rw [← (hg x).1, h, gw])
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      (hg x).1, Equiv.swap_apply_of_ne_of_ne hxv hxw, true_and, (hg x).2]
    simp [hxv, hxw]
  · intro f hf
    obtain ⟨hf, hfv⟩ := mem_filter.1 hf
    rw [mem_Inv] at hf ⊢
    have fw : f w = v := by rw [← hfv, (hf v).1]
    intro x
    by_cases hxv : x = v
    · subst hxv; simp [hfv, Equiv.swap_apply_right]
    by_cases hxw : x = w
    · subst hxw; simp [fw, Equiv.swap_apply_left]
    have h1 : f x ≠ v := fun h => hxw (by rw [← (hf x).1, h, hfv])
    have h2 : f x ≠ w := fun h => hxv (by rw [← (hf x).1, h, fw])
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      (hf x).1, Equiv.swap_apply_of_ne_of_ne hxv hxw, true_and, (hf x).2]
    simp [hxv, hxw]

def D : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | m + 2 => (m + 1) * D m

lemma card_Inv (t : Finset α) : (Inv t).card = D t.card := by
  induction h : t.card using Nat.strong_induction_on generalizing t with | _ m ih =>
  rcases t.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · subst h
    have : Inv (∅ : Finset α) = {1} := by
      ext f; simp only [mem_Inv, notMem_empty, not_false_eq_true, iff_true, mem_singleton]
      exact ⟨fun hf => by ext x; simp [(hf x).2], fun hf => by subst hf; simp⟩
    simp [this, D]
  · rw [card_eq_sum_card_fiberwise fun f hf => mem_erase.2 ⟨(Inv_mem hf hv).2, (Inv_mem hf hv).1⟩]
    have hfib : ∀ w ∈ t.erase v, ((Inv t).filter (fun f => f v = w)).card = D (m - 2) := fun w hw => by
      obtain ⟨hwv, hwt⟩ := mem_erase.1 hw
      rw [card_eq_sum_ones, sum_fiber hv hwt hwv.symm, ← card_eq_sum_ones]
      have hc : ((t.erase v).erase w).card = m - 2 := by rw [card_erase_of_mem hw, card_erase_of_mem hv, h]; omega
      rw [← hc]
      exact ih _ (by rw [hc]; have := card_pos.2 ⟨v, hv⟩; omega) _ rfl
    rw [sum_congr rfl hfib, sum_const, card_erase_of_mem hv, smul_eq_mul]
    rcases m with _ | _ | m
    · exact absurd h (card_pos.2 ⟨v, hv⟩).ne'
    · simp [h, D]
    · simp [h, D]

variable (G : SimpleGraph α) [DecidableRel G.Adj]

noncomputable def wt (s : Finset α) (f : Equiv.Perm α) : ℤ[X] :=
  ∏ x ∈ s, if f x ∈ s ∧ G.Adj x (f x) then 1 else X

noncomputable def W (t s : Finset α) : ℤ[X] := ∑ f ∈ Inv t, wt G s f

lemma wt_split {t s : Finset α} (hst : s ⊆ t) {v : α} (hv : v ∈ s) {f : Equiv.Perm α} (hf : f ∈ Inv t) :
    wt G s f = X * wt G (s.erase v) f +
      if f v ∈ s ∧ G.Adj v (f v) then (1 - X ^ 2) * wt G ((s.erase v).erase (f v)) f else 0 := by
  have hff (x) : f (f x) = x := ((mem_Inv.1 hf) x).1
  have hwv : f v ≠ v := (Inv_mem hf (hst hv)).2
  have key (x) (h1 : x ≠ v) (h2 : x ≠ f v) : f x ≠ v ∧ f x ≠ f v :=
    ⟨fun h => h2 (by rw [← h, hff]), fun h => h1 (by rw [← hff x, h, hff])⟩
  unfold wt; rw [← mul_prod_erase s _ hv]
  split_ifs with hr
  · obtain ⟨hws, hadj⟩ := hr
    have hws' : f v ∈ s.erase v := mem_erase.2 ⟨hwv, hws⟩
    rw [← mul_prod_erase (s.erase v) _ hws', ← mul_prod_erase (s.erase v) _ hws']
    have ec (u : Finset α) (hu : ∀ x ∈ (s.erase v).erase (f v), (f x ∈ u ↔ f x ∈ (s.erase v).erase (f v))) :
        (∏ x ∈ (s.erase v).erase (f v), if f x ∈ u ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) =
          ∏ x ∈ (s.erase v).erase (f v), if f x ∈ (s.erase v).erase (f v) ∧ G.Adj x (f x) then 1 else X :=
      prod_congr rfl fun x hx => by simp [hu x hx]
    rw [ec s fun x hx => by obtain ⟨h1, h2⟩ := key x (mem_erase.1 (mem_erase.1 hx).2).1 (mem_erase.1 hx).1; simp [h1, h2],
      ec (s.erase v) fun x hx => by obtain ⟨h1, h2⟩ := key x (mem_erase.1 (mem_erase.1 hx).2).1 (mem_erase.1 hx).1; simp [h1, h2]]
    simp only [hff, hadj.symm, hv, mem_erase, ne_eq, not_true_eq_false, false_and, and_self, if_true, if_false]
    ring
  · rw [add_zero]; congr 1
    refine prod_congr rfl fun x hx => ?_
    by_cases hxw : x = f v
    · subst hxw
      have hn : ¬G.Adj (f v) v := fun h => hr ⟨(mem_erase.1 hx).2, h.symm⟩
      simp [hff, hn]
    · simp [(key x (mem_erase.1 hx).1 hxw).1]

lemma W_rec {t s : Finset α} (hst : s ⊆ t) {v : α} (hv : v ∈ s) :
    W G t s = X * W G t (s.erase v) + (1 - X ^ 2) *
      ∑ w ∈ s.filter (G.Adj v), W G ((t.erase v).erase w) ((s.erase v).erase w) := by
  unfold W
  rw [sum_congr rfl fun f hf => wt_split G hst hv hf, sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, ← mul_sum]
  congr 2
  rw [← sum_fiberwise_of_maps_to (g := fun f => f v) (t := s.filter (G.Adj v)) fun f hf => by rw [mem_filter] at hf ⊢; exact hf.2]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_filter] at hw
  have hfl : ((Inv t).filter fun f => f v ∈ s ∧ G.Adj v (f v)).filter (fun f => f v = w) =
      (Inv t).filter fun f => f v = w := by
    rw [filter_filter]; exact filter_congr fun f _ => ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
  rw [hfl, sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], sum_fiber (hst hv) (hst hw.1) (G.ne_of_adj hw.2)]
  refine sum_congr rfl fun g hg => prod_congr rfl fun x hx => ?_
  have hgx := (Inv_mem hg (by simp only [mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.1, hst hx.2.2⟩)).1
  simp only [mem_erase] at hgx
  rw [show (Equiv.swap v w * g) x = g x from Equiv.swap_apply_of_ne_of_ne hgx.2.1 hgx.1]

lemma W_empty (t : Finset α) : W G t ∅ = C ((D t.card : ℕ) : ℤ) := by simp [W, wt, ← card_Inv t]

lemma coeff_rec {p q r : ℤ[X]} (h : p = X * q + (1 - X ^ 2) * r) (e : ℕ) :
    p.coeff e = (if 1 ≤ e then q.coeff (e - 1) else 0) + r.coeff e - (if 2 ≤ e then r.coeff (e - 2) else 0) := by
  subst h
  rw [show (X : ℤ[X]) * q + (1 - X ^ 2) * r = X ^ 1 * q + r - X ^ 2 * r by ring]
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul']

lemma W_rec' {t s : Finset α} (hst : s ⊆ t) {v : α} (hv : v ∈ s) (N : Finset α) (hN : ∀ w, w ∈ N ↔ w ∈ s ∧ G.Adj v w) :
    W G t s = X * W G t (s.erase v) + (1 - X ^ 2) * ∑ w ∈ N, W G ((t.erase v).erase w) ((s.erase v).erase w) := by
  rw [W_rec G hst hv, show s.filter (G.Adj v) = N by ext w; simp [hN]]

omit [Fintype α] in
lemma sub1 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v : α} (hv : v ∈ s) :
    s.erase v ⊆ t ∧ t.card = (s.erase v).card + (j + 1) :=
  ⟨(erase_subset v s).trans hst, by rw [card_erase_of_mem hv, hcard]; have := card_pos.2 ⟨v, hv⟩; omega⟩

omit [Fintype α] in
lemma sub2 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v w : α}
    (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    (s.erase v).erase w ⊆ (t.erase v).erase w ∧ ((t.erase v).erase w).card = ((s.erase v).erase w).card + j := by
  have hw' : w ∈ s.erase v := mem_erase.2 ⟨hvw.symm, hw⟩
  refine ⟨erase_subset_erase w (erase_subset_erase v hst), ?_⟩
  rw [card_erase_of_mem hw', card_erase_of_mem hv, card_erase_of_mem (erase_subset_erase v hst hw'), card_erase_of_mem (hst hv), hcard]
  have : 2 ≤ s.card := by
    simpa [card_pair hvw] using card_le_card (show ({v, w} : Finset α) ⊆ s by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  omega

lemma case0 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v : α}
    (hv : v ∈ s) (hN : ∀ w ∈ s, ¬G.Adj v w) {A : ℕ → ℤ}
    (hA : s.erase v ⊆ t → t.card = (s.erase v).card + (j + 1) → ∀ e, (W G t (s.erase v)).coeff e = A e) (e : ℕ) :
    (W G t s).coeff e = if 1 ≤ e then A (e - 1) else 0 := by
  have h := W_rec' G hst hv ∅ fun w => by simp; exact hN w
  rw [sum_empty] at h; obtain ⟨h1, h2⟩ := sub1 hst hcard hv
  simp [coeff_rec h e, hA h1 h2]

lemma case1 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v w : α}
    (hv : v ∈ s) (hN : ∀ x, x ∈ ({w} : Finset α) ↔ x ∈ s ∧ G.Adj v x) {A B : ℕ → ℤ}
    (hA : s.erase v ⊆ t → t.card = (s.erase v).card + (j + 1) → ∀ e, (W G t (s.erase v)).coeff e = A e)
    (hB : (s.erase v).erase w ⊆ (t.erase v).erase w → ((t.erase v).erase w).card = ((s.erase v).erase w).card + j →
      ∀ e, (W G ((t.erase v).erase w) ((s.erase v).erase w)).coeff e = B e) (e : ℕ) :
    (W G t s).coeff e = (if 1 ≤ e then A (e - 1) else 0) + B e - (if 2 ≤ e then B (e - 2) else 0) := by
  have h := W_rec' G hst hv _ hN; rw [sum_singleton] at h
  obtain ⟨h1, h2⟩ := sub1 hst hcard hv
  have hw := (hN w).1 (mem_singleton_self w)
  obtain ⟨h3, h4⟩ := sub2 hst hcard hv hw.1 (G.ne_of_adj hw.2)
  simp only [coeff_rec h e, hA h1 h2, hB h3 h4]

lemma case2 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j)
    {v w₁ w₂ : α} (hv : v ∈ s) (h12 : w₁ ≠ w₂)
    (hN : ∀ x, x ∈ ({w₁, w₂} : Finset α) ↔ x ∈ s ∧ G.Adj v x) {A B B' : ℕ → ℤ}
    (hA : s.erase v ⊆ t → t.card = (s.erase v).card + (j + 1) → ∀ e, (W G t (s.erase v)).coeff e = A e)
    (hB : (s.erase v).erase w₁ ⊆ (t.erase v).erase w₁ → ((t.erase v).erase w₁).card = ((s.erase v).erase w₁).card + j →
      ∀ e, (W G ((t.erase v).erase w₁) ((s.erase v).erase w₁)).coeff e = B e)
    (hB' : (s.erase v).erase w₂ ⊆ (t.erase v).erase w₂ → ((t.erase v).erase w₂).card = ((s.erase v).erase w₂).card + j →
      ∀ e, (W G ((t.erase v).erase w₂) ((s.erase v).erase w₂)).coeff e = B' e) (e : ℕ) :
    (W G t s).coeff e = (if 1 ≤ e then A (e - 1) else 0) + (B e + B' e) - (if 2 ≤ e then B (e - 2) + B' (e - 2) else 0) := by
  have h := W_rec' G hst hv _ hN; rw [sum_pair h12] at h
  obtain ⟨h1, h2⟩ := sub1 hst hcard hv
  have hw₁ := (hN w₁).1 (by simp); have hw₂ := (hN w₂).1 (by simp)
  obtain ⟨h3, h4⟩ := sub2 hst hcard hv hw₁.1 (G.ne_of_adj hw₁.2)
  obtain ⟨h5, h6⟩ := sub2 hst hcard hv hw₂.1 (G.ne_of_adj hw₂.2)
  simp only [coeff_rec h e, coeff_add, hA h1 h2, hB h3 h4, hB' h5 h6]

end gen

abbrev St := ℕ → ℕ → ℕ → ℤ

def s1 (x : St) (j e : ℕ) : ℤ :=
  (if 1 ≤ e then x 0 (j + 1) (e - 1) else 0) + x 1 j e - (if 2 ≤ e then x 1 j (e - 2) else 0)

def step (x : St) : St
  | 0, j, e => (if 1 ≤ e then s1 x (j + 1) (e - 1) else 0) + (x 2 j e + x 0 j e) -
      (if 2 ≤ e then x 2 j (e - 2) + x 0 j (e - 2) else 0)
  | 1, j, e => s1 x j e
  | _ + 2, j, e => (if 1 ≤ e then s1 x (j + 1) (e - 1) else 0) + x 0 j e - (if 2 ≤ e then x 0 j (e - 2) else 0)

def v0 : St := fun σ j e => if σ = 0 ∧ e = 0 then D j else 0

def V : ℕ → St
  | 0 => v0
  | a + 1 => step (V a)

abbrev L (n : ℕ) : SimpleGraph (Fin 2 × Fin n) := SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n

lemma adj2 (r x : Fin 2) : (SimpleGraph.pathGraph 2).Adj r x ↔ x ≠ r := by
  fin_cases r <;> fin_cases x <;> simp [SimpleGraph.pathGraph_adj]

lemma ladj {n : ℕ} (x y : Fin 2 × Fin n) : (L n).Adj x y ↔
    (y.1 ≠ x.1 ∧ x.2 = y.2) ∨ ((x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1 = y.1) := by
  show (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).Adj x y ↔ _
  rw [SimpleGraph.boxProd_adj, adj2, SimpleGraph.pathGraph_adj]

section ladder
variable (n : ℕ) [DecidableRel (L n).Adj]

def C0 (a : ℕ) : Prop := a ≤ n → ∀ (s t : Finset (Fin 2 × Fin n)) (j e : ℕ),
  (∀ x, x ∈ s ↔ x.2.val < a) → s ⊆ t → t.card = s.card + j → (W (L n) t s).coeff e = V a 0 j e

def C1 (a : ℕ) : Prop := a + 1 ≤ n → ∀ (r : Fin 2) (s t : Finset (Fin 2 × Fin n)) (j e : ℕ),
  (∀ x, x ∈ s ↔ x.2.val < if x.1 = r then a + 1 else a) → s ⊆ t → t.card = s.card + j →
    (W (L n) t s).coeff e = V (a + 1) 1 j e

def C2 (a : ℕ) : Prop := a + 2 ≤ n → ∀ (r : Fin 2) (s t : Finset (Fin 2 × Fin n)) (j e : ℕ),
  (∀ x, x ∈ s ↔ x.2.val < if x.1 = r then a + 2 else a) → s ⊆ t → t.card = s.card + j →
    (W (L n) t s).coeff e = V (a + 1) 2 j e

lemma c0_zero : C0 n 0 := fun _ s t j e hs _ hcard => by
  have hs0 : s = ∅ := by ext x; simp [hs]
  subst hs0; simp [W_empty, V, v0, hcard]

lemma c1_zero (h0 : C0 n 0) : C1 n 0 := fun hn r s t j e hs hst hcard => by
  have hv : ((r, ⟨0, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case0 (L n) hst hcard hv (A := fun e => V 0 0 (j + 1) e)]
  · simp [V, step, s1, v0]
  · rintro ⟨w1, w2⟩ hw hadj; rw [hs] at hw
    simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hadj hw; split_ifs at hw <;> omega
  · intro h1 h2 e
    exact h0 (by omega) _ _ _ _ (fun ⟨x1, x2⟩ => by rw [mem_erase, hs]; simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]; split_ifs <;> omega) h1 h2

lemma c2_of (a : ℕ) (h0 : C0 n a) (h1 : C1 n a) : C2 n a := fun hn r s t j e hs hst hcard => by
  have hv : ((r, ⟨a + 1, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case1 (L n) hst hcard hv (w := (r, ⟨a, by omega⟩)) (A := fun e => V (a + 1) 1 (j + 1) e) (B := fun e => V a 0 j e)]
  · rfl
  · rintro ⟨x1, x2⟩; fin_cases r <;> fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h2 h3 e; exact h1 (by omega) r _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3
  · intro h2 h3 e; exact h0 (by omega) _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3

lemma c1_succ (a : ℕ) (h0 : C0 n (a + 1)) (h1 : C1 n a) : C1 n (a + 1) := fun hn r s t j e hs hst hcard => by
  have hv : ((r, ⟨a + 1, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case1 (L n) hst hcard hv (w := (r, ⟨a, by omega⟩)) (A := fun e => V (a + 1) 0 (j + 1) e) (B := fun e => V (a + 1) 1 j e)]
  · rfl
  · rintro ⟨x1, x2⟩; fin_cases r <;> fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h2 h3 e; exact h0 (by omega) _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3
  · intro h2 h3 e; exact h1 (by omega) (r + 1) _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3

lemma c0_one (h0 : C0 n 0) (h1 : C1 n 0) : C0 n 1 := fun hn s t j e hs hst hcard => by
  have hv : ((0, ⟨0, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case1 (L n) hst hcard hv (w := (1, ⟨0, by omega⟩)) (A := fun e => V 1 1 (j + 1) e) (B := fun e => V 0 0 j e)]
  · simp [V, step, v0]
  · rintro ⟨x1, x2⟩; fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h2 h3 e; exact h1 (by omega) 1 _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases x1 <;> simp [hs, Fin.ext_iff]) h2 h3
  · intro h2 h3 e; exact h0 (by omega) _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases x1 <;> simp [hs, Fin.ext_iff]) h2 h3

lemma c0_succ2 (a : ℕ) (h0 : C0 n (a + 1)) (h1 : C1 n (a + 1)) (h2 : C2 n a) : C0 n (a + 2) :=
    fun hn s t j e hs hst hcard => by
  have hv : ((0, ⟨a + 1, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case2 (L n) hst hcard hv (w₁ := (0, ⟨a, by omega⟩)) (w₂ := (1, ⟨a + 1, by omega⟩))
    (A := fun e => V (a + 2) 1 (j + 1) e) (B := fun e => V (a + 1) 2 j e) (B' := fun e => V (a + 1) 0 j e)]
  · rfl
  · simp
  · rintro ⟨x1, x2⟩; fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h3 h4 e; exact h1 (by omega) 1 _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h3 h4
  · intro h3 h4 e; exact h2 (by omega) 1 _ _ _ _ (fun ⟨x1, x2⟩ => by (fin_cases x1 <;> simp [hs, Fin.ext_iff]); omega) h3 h4
  · intro h3 h4 e; exact h0 (by omega) _ _ _ _ (fun ⟨x1, x2⟩ => by fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h3 h4

lemma call (a : ℕ) : C0 n a ∧ C1 n a ∧ C2 n a ∧ C0 n (a + 1) := by
  induction a with
  | zero => have h0 := c0_zero n; have h1 := c1_zero n h0; exact ⟨h0, h1, c2_of n 0 h0 h1, c0_one n h0 h1⟩
  | succ a ih =>
    obtain ⟨_, h1, h2, h0'⟩ := ih; have h1' := c1_succ n a h0' h1
    exact ⟨h0', h1', c2_of n (a + 1) h0' h1', c0_succ2 n a h0' h1' h2⟩

lemma coeff_full (e : ℕ) : (W (L n) univ univ).coeff e = V n 0 0 e :=
  (call n n).1 le_rfl univ univ 0 e (by simp) (subset_refl _) (by simp)

end ladder

lemma ladderAdj_iff {n : ℕ} (u v : Fin 2 × Fin n) : OMA.S_oeis_a318270.ladderAdj u v ↔ (L n).Adj u v := by
  rw [ladj]; unfold OMA.S_oeis_a318270.ladderAdj; tauto

open Classical in
lemma a_eq (n : ℕ) : (OMA.S_oeis_a318270.a n : ℤ) = V n 0 0 10 := by
  rw [← coeff_full n 10]; unfold OMA.S_oeis_a318270.a W wt
  rw [finsetSum_coeff]
  simp only [mem_univ, true_and, prod_ite, prod_const_one, prod_const, one_mul, coeff_X_pow]
  rw [sum_boole, Inv, filter_filter]; congr 2
  refine filter_congr fun f _ => ?_
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 × Fin n))) fun v => (L n).Adj v (f v)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  rw [filter_congr fun v _ => ladderAdj_iff v (f v)]
  simp only [mem_univ, not_true_eq_false, iff_false, ne_eq]
  exact ⟨fun ⟨h3, h4⟩ => ⟨h3, by omega⟩, fun ⟨h3, h4⟩ => ⟨h3, by omega⟩⟩

def qc (i : ℕ) : ℤ := [1, -11, 49, -105, 75, 123, -278, 82, 250, -210, -90, 150, 5, -55, 5, 11, -1, -1].getD i 0
def pc (i : ℕ) : ℤ := [0, 0, 0, 0, 0, 186, 1620, 5502, 9636, 10020, 6612, 3012, 888, 228, 20, 6, 0].getD i 0

lemma step_congr {x y : St} (h : ∀ σ j e, σ ≤ 2 → j + e ≤ 10 → x σ j e = y σ j e)
    (σ j e : ℕ) (hσ : σ ≤ 2) (hje : j + e ≤ 10) : step x σ j e = step y σ j e := by
  rcases σ with _ | _ | _ | σ
  · simp only [step, s1]; split_ifs <;> simp (disch := omega) only [h]
  · simp only [step, s1]; split_ifs <;> simp (disch := omega) only [h]
  · simp only [step, s1]; split_ifs <;> simp (disch := omega) only [h]
  · omega

lemma step_sum (c : ℕ → ℤ) (x : ℕ → St) (s : Finset ℕ) (σ j e : ℕ) :
    step (fun σ j e => ∑ i ∈ s, c i * x i σ j e) σ j e = ∑ i ∈ s, c i * step (x i) σ j e := by
  rcases σ with _ | _ | σ <;> simp only [step, s1] <;> split_ifs <;>
    simp only [mul_add, mul_sub, mul_zero, sub_zero, sum_add_distrib, sum_sub_distrib, sum_const_zero]

def mkSt (f : St) : List (List (List ℤ)) :=
  (List.range 3).map fun σ => (List.range 11).map fun j => (List.range (11 - j)).map fun e => f σ j e

def rdSt (t : List (List (List ℤ))) : St := fun σ j e => ((t.getD σ []).getD j []).getD e 0

lemma getD_map_range {α} (d : α) (n i : ℕ) (hi : i < n) (f : ℕ → α) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

lemma rdSt_mkSt (f : St) (σ j e : ℕ) (hσ : σ ≤ 2) (hje : j + e ≤ 10) :
    rdSt (mkSt f) σ j e = f σ j e := by
  unfold rdSt mkSt
  rw [getD_map_range _ 3 σ (by omega), getD_map_range _ 11 j (by omega), getD_map_range _ (11 - j) e (by omega)]

def stAt : ℕ → List (List (List ℤ))
  | 0 => mkSt v0
  | a + 1 => mkSt (step (rdSt (stAt a)))

lemma stAt_eq (a : ℕ) : ∀ σ j e, σ ≤ 2 → j + e ≤ 10 → rdSt (stAt a) σ j e = V a σ j e := by
  induction a with
  | zero => intro σ j e hσ hje; exact rdSt_mkSt v0 σ j e hσ hje
  | succ a ih =>
    intro σ j e hσ hje
    rw [stAt, rdSt_mkSt _ σ j e hσ hje]; exact step_congr ih σ j e hσ hje

def buildTb : ℕ → List (List (List ℤ)) → List (List (List (List ℤ)))
  | 0, cur => [cur]
  | k + 1, cur => cur :: buildTb k (mkSt (step (rdSt cur)))

lemma buildTb_getD (k d a : ℕ) (hd : d ≤ k) : (buildTb k (stAt a)).getD d [] = stAt (a + d) := by
  induction d generalizing k a with
  | zero => cases k <;> simp [buildTb]
  | succ d ih =>
    rcases k with _ | k
    · omega
    · simp only [buildTb, List.getD_cons_succ]
      change (buildTb k (stAt (a + 1))).getD d [] = _
      rw [ih k (a + 1) (by omega), show a + 1 + d = a + (d + 1) by omega]

def tb : List (List (List (List ℤ))) := buildTb 17 (stAt 0)
def T (a σ j e : ℕ) : ℤ := rdSt (tb.getD a []) σ j e

lemma V_T (a : ℕ) (ha : a ≤ 17) (σ j e : ℕ) (hσ : σ ≤ 2) (hje : j + e ≤ 10) : V a σ j e = T a σ j e := by
  unfold T tb; rw [buildTb_getD 17 a 0 ha, zero_add, stAt_eq a σ j e hσ hje]

lemma list_sum_map_range (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, sum_range_succ, ih]; simp

def checkTb (h : List (List (List (List ℤ)))) : Bool :=
  ((List.range 3).all fun σ => (List.range 11).all fun j => (List.range (11 - j)).all fun e =>
    ((List.range 18).map fun i => qc i * rdSt (h.getD (17 - i) []) σ j e).sum == 0) &&
  ((List.range 17).all fun N =>
    ((List.range 18).map fun i => qc i * (if i ≤ N then rdSt (h.getD (N - i) []) 0 0 10 else 0)).sum == pc N)

lemma okTb_true : checkTb tb = true := by decide +kernel

def Y (m : ℕ) : St := fun σ j e => ∑ i ∈ range 18, qc i * V (m + 17 - i) σ j e

lemma Y_zero (m σ j e : ℕ) (hσ : σ ≤ 2) (hje : j + e ≤ 10) : Y m σ j e = 0 := by
  induction m generalizing σ j e with
  | zero =>
    have hok := okTb_true; unfold checkTb at hok
    have h0 := (Eq.mp (Bool.and_eq_true _ _) hok).1
    have h1 := List.all_eq_true.1 h0 σ (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 j (List.mem_range.2 (by omega))
    have h3 := beq_iff_eq.1 (List.all_eq_true.1 h2 e (List.mem_range.2 (by omega)))
    rw [list_sum_map_range] at h3
    unfold Y; rw [← h3]
    exact sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [zero_add, V_T _ (by omega) σ j e hσ hje]; rfl
  | succ m ih =>
    have hs : Y (m + 1) σ j e = step (Y m) σ j e := by
      unfold Y; rw [step_sum]
      exact sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [show m + 1 + 17 - i = m + 17 - i + 1 by omega]; rfl
    rw [hs, step_congr (y := fun _ _ _ => 0) ih σ j e hσ hje]
    rcases σ with _ | _ | σ <;> simp [step, s1]

lemma int_id (N : ℕ) : ∑ i ∈ range 18, qc i * (if i ≤ N then V (N - i) 0 0 10 else 0) = pc N := by
  by_cases hN : N < 17
  · have hok := okTb_true; unfold checkTb at hok
    have h0 := (Eq.mp (Bool.and_eq_true _ _) hok).2
    have h1 := beq_iff_eq.1 (List.all_eq_true.1 h0 N (List.mem_range.2 hN))
    rw [list_sum_map_range] at h1; rw [← h1]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [V_T _ (by omega) 0 0 10 (by omega) (by omega)]; rfl
    · rfl
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 17 := ⟨N - 17, by omega⟩
    have hp : pc (m + 17) = 0 := by unfold pc; rw [List.getD_eq_default _ _ (by simp)]
    rw [hp, ← Y_zero m 0 0 10 (by omega) (by omega)]
    exact sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [if_pos (by omega)]

end OMA.L318270

open OMA.L318270 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a318270.main := by
  have hQ : ((1 - X) ^ 5 * (1 - X - X ^ 2) ^ 6 : PowerSeries ℚ) = ∑ i ∈ range 18, ((qc i : ℤ) : PowerSeries ℚ) * X ^ i := by
    simp only [sum_range_succ, sum_range_zero, qc, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hP : (X ^ 2 * (6 * X ^ 13 + 20 * X ^ 12 + 228 * X ^ 11 + 888 * X ^ 10 + 3012 * X ^ 9 +
        6612 * X ^ 8 + 10020 * X ^ 7 + 9636 * X ^ 6 + 5502 * X ^ 5 + 1620 * X ^ 4 + 186 * X ^ 3) : PowerSeries ℚ) =
      ∑ i ∈ range 18, ((pc i : ℤ) : PowerSeries ℚ) * X ^ i := by
    simp only [sum_range_succ, sum_range_zero, pc, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]; push_cast; ring
  rw [hQ, hP]; ext N
  have ct1 (f : ℕ → ℚ) (c : ℚ) (i : ℕ) : coeff N (mk f * (C c * X ^ i)) = c * if i ≤ N then f (N - i) else 0 := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have ct2 (c : ℚ) (i : ℕ) : coeff N (C c * X ^ i) = if N = i then c else 0 := by
    rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> simp
  simp only [← map_intCast (C (R := ℚ)), mul_sum, map_sum, ct1, ct2, sum_ite_eq,
    show ∀ n, ((OMA.S_oeis_a318270.a n : ℕ) : ℚ) = (V n 0 0 10 : ℤ) from fun n => by rw [← a_eq]; push_cast; rfl]
  have h4 : (if N ∈ range 18 then (pc N : ℚ) else 0) = pc N := by
    split_ifs with h
    · rfl
    · rw [mem_range] at h; rw [show pc N = 0 by unfold pc; rw [List.getD_eq_default _ _ (by simp; omega)]]; simp
  rw [h4, ← int_id N]; push_cast
  exact sum_congr rfl fun i _ => by split_ifs <;> simp
