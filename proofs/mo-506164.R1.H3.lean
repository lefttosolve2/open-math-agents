import OMAReductions.R_mo_506164_R1

-- Credit: @Takagi-Keen

open Finset OMA.S_mo_506164

namespace SpanningTreeFormulas

/-- The removed and inserted labels are uniquely determined by a Johnson edge. -/
theorem johnson_adj_iff_unique_exchange {n k : ℕ} (S T : SubsetOfSize n k) :
    (johnson n k).Adj S T ↔
      ∃! e : Fin n × Fin n, S.val \ T.val = {e.1} ∧ T.val \ S.val = {e.2} := by
  change ((S.val \ T.val).card = 1 ∧ (T.val \ S.val).card = 1) ↔ _
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp ht
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    rintro ⟨c, d⟩ ⟨hc, hd⟩
    exact Prod.ext (Finset.singleton_inj.mp (hc.symm.trans ha))
      (Finset.singleton_inj.mp (hd.symm.trans hb))
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, _⟩
    simp [ha, hb]

/-- The coordinate witness for the exchange recovers its target subset. -/
theorem exchange_target {n k : ℕ} (S T : SubsetOfSize n k) {a b : Fin n}
    (ha : S.val \ T.val = {a}) (hb : T.val \ S.val = {b}) :
    T.val = insert b (S.val.erase a) := by
  ext x
  have h₁ : (x ∈ S.val ∧ x ∉ T.val) ↔ x = a := by
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using
      (show x ∈ S.val \ T.val ↔ x ∈ ({a} : Finset _) by rw [ha])
  have h₂ : (x ∈ T.val ∧ x ∉ S.val) ↔ x = b := by
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using
      (show x ∈ T.val \ S.val ↔ x ∈ ({b} : Finset _) by rw [hb])
  simp only [Finset.mem_insert, Finset.mem_erase]
  tauto

end SpanningTreeFormulas


open OMA.S_mo_506164 Matrix Polynomial
open scoped BigOperators Classical

namespace SpanningTreeFormulas

/-- Incidence between consecutive subset sizes. -/
def inclusionMatrix (n k : ℕ) : Matrix (SubsetOfSize n (k+1)) (SubsetOfSize n k) ℝ :=
  fun upper lower => if lower.val ⊆ upper.val then 1 else 0

private theorem layer_card (n k : ℕ) :
    Fintype.card (SubsetOfSize n k) = n.choose k := by simp [SubsetOfSize]

private def replaceLabel {n k : ℕ} (s : SubsetOfSize n k) (a : ↥s.val) (b : ↥s.valᶜ) :
    SubsetOfSize n k :=
  ⟨insert b.val (s.val.erase a.val), by
    have hb := Finset.mem_compl.mp b.property
    have hba : b.val ∉ s.val.erase a.val := fun h => hb (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hba]
    have hcard := Finset.card_erase_add_one a.property
    omega⟩

private theorem replacement_differences {n k : ℕ} (s : SubsetOfSize n k)
    (a : ↥s.val) (b : ↥s.valᶜ) :
    s.val \ (replaceLabel s a b).val = {a.val} ∧
      (replaceLabel s a b).val \ s.val = {b.val} := by
  have ha := a.property
  have hb := Finset.mem_compl.mp b.property
  constructor <;> ext x <;>
    simp only [replaceLabel, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_singleton] <;> grind

/-- A neighbor is specified uniquely by the present label removed and the
absent label inserted; in particular the degree is k(n-k). -/
theorem johnson_degree (n k : ℕ) (s : SubsetOfSize n k) :
    (johnson n k).degree s = k * (n-k) := by
  classical
  let f (p : ↥s.val × ↥s.valᶜ) : (johnson n k).neighborSet s :=
    ⟨replaceLabel s p.1 p.2, by
      obtain ⟨h₁,h₂⟩ := replacement_differences s p.1 p.2
      change (s.val \ _).card = 1 ∧ (_ \ s.val).card = 1
      simp [h₁,h₂]⟩
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : (replaceLabel s a b).val = (replaceLabel s c d).val :=
      congrArg Subtype.val (congrArg Subtype.val h)
    obtain ⟨ha,hb⟩ := replacement_differences s a b
    obtain ⟨hc,hd⟩ := replacement_differences s c d
    rw [he] at ha hb
    exact Prod.ext (Subtype.ext (Finset.singleton_inj.mp (ha.symm.trans hc)))
      (Subtype.ext (Finset.singleton_inj.mp (hb.symm.trans hd)))
  have surj : Function.Surjective f := by
    intro t
    obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, _⟩ := (johnson_adj_iff_unique_exchange s t.val).mp t.property
    have hmem₁ : a ∈ s.val \ t.val.val := by rw [ha]; exact Finset.mem_singleton_self _
    have hmem₂ : b ∈ t.val.val \ s.val := by rw [hb]; exact Finset.mem_singleton_self _
    refine ⟨(⟨a,(Finset.mem_sdiff.mp hmem₁).1⟩, ⟨b,Finset.mem_compl.mpr (Finset.mem_sdiff.mp hmem₂).2⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (exchange_target s t.val ha hb).symm
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  simpa only [Fintype.card_prod, Fintype.card_coe, Finset.card_compl, s.property,
    Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] using hcard.symm

private theorem subsets_contained (n k : ℕ) (a : Finset (Fin n)) :
    (∑ x : SubsetOfSize n k, if x.val ⊆ a then (1 : ℝ) else 0) = a.card.choose k := by
  let e : {x : SubsetOfSize n k // x.val ⊆ a} ≃ ↥(a.powersetCard k) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_powersetCard.mpr ⟨x.property, x.val.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩,
        (Finset.mem_powersetCard.mp x.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Finset.card_powersetCard, Fintype.card_subtype] at h
  rw [Finset.sum_boole, h]

/-- The rows indexed by two upper sets have one common contribution per
lower set contained in their intersection. -/
theorem upper_gram_entry (n k : ℕ) (s t : SubsetOfSize n (k+1)) :
    (inclusionMatrix n k * (inclusionMatrix n k).transpose) s t =
      ((s.val ∩ t.val).card.choose k : ℝ) := by
  rw [Matrix.mul_apply, ← subsets_contained n k (s.val ∩ t.val)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : x.val ⊆ s.val <;> by_cases ht : x.val ⊆ t.val <;>
    simp [inclusionMatrix, Matrix.transpose_apply, hs, ht, Finset.subset_inter_iff]

private theorem subsets_containing (n k : ℕ) (hk : k ≤ n) (a : Finset (Fin n)) :
    (∑ x : SubsetOfSize n k, if a ⊆ x.val then (1 : ℝ) else 0) =
      ((n-a.card).choose (n-k) : ℝ) := by
  let e : {x : SubsetOfSize n k // a ⊆ x.val} ≃ ↥(aᶜ.powersetCard (n-k)) :=
    { toFun := fun x => ⟨x.val.valᶜ, Finset.mem_powersetCard.mpr
        ⟨compl_le_compl x.property, by rw [Finset.card_compl, Fintype.card_fin, x.val.property]⟩⟩
      invFun := fun x => ⟨⟨x.valᶜ, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp x.property).2]
        omega⟩, by
        have h := compl_le_compl (Finset.mem_powersetCard.mp x.property).1
        simpa using h⟩
      left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; simp
      right_inv := fun x => by apply Subtype.ext; simp }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
    Fintype.card_subtype] at h
  rw [Finset.sum_boole, h]

/-- The columns indexed by two lower sets count the upper sets containing
their union, equivalently complements contained in the complement of the union. -/
theorem lower_gram_entry (n k : ℕ) (hk : k+1 ≤ n) (s t : SubsetOfSize n k) :
    ((inclusionMatrix n k).transpose * inclusionMatrix n k) s t =
      ((n - (s.val ∪ t.val).card).choose (n-(k+1)) : ℝ) := by
  rw [Matrix.mul_apply, ← subsets_containing n (k+1) hk (s.val ∪ t.val)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : s.val ⊆ x.val <;> by_cases ht : t.val ⊆ x.val <;>
    simp [inclusionMatrix, Matrix.transpose_apply, hs, ht, Finset.union_subset_iff]

private theorem intersection_lt {n k : ℕ} {s t : SubsetOfSize n k} (h : s ≠ t) :
    (s.val ∩ t.val).card < k := by
  by_contra! hn
  have hs := Finset.eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ s.val from Finset.inter_subset_left)
    (show s.val.card ≤ (s.val ∩ t.val).card by simpa only [s.property] using hn)
  have ht := Finset.eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ t.val from Finset.inter_subset_right)
    (show t.val.card ≤ (s.val ∩ t.val).card by simpa only [t.property] using hn)
  exact h (Subtype.ext (hs.symm.trans ht))

private theorem adj_iff_inter_card {n k : ℕ} (s t : SubsetOfSize n k) :
    (johnson n k).Adj s t ↔ (s.val ∩ t.val).card + 1 = k := by
  have h₁ := Finset.card_sdiff_add_card_inter s.val t.val
  have h₂ := Finset.card_sdiff_add_card_inter t.val s.val
  rw [Finset.inter_comm t.val s.val] at h₂
  rw [s.property] at h₁
  rw [t.property] at h₂
  change ((s.val \ t.val).card = 1 ∧ (t.val \ s.val).card = 1) ↔ _
  omega

private theorem negative_lap_entry {n k : ℕ} (s t : SubsetOfSize n k) :
    (-((johnson n k).lapMatrix ℝ)) s t =
      (if (johnson n k).Adj s t then 1 else 0) -
        (if s = t then ((k * (n-k) : ℕ) : ℝ) else 0) := by
  by_cases h : s = t
  · subst t
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      johnson_degree]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, h]

private theorem upper_shift (n k : ℕ) (hk : k+1 ≤ n) :
    -((johnson n (k+1)).lapMatrix ℝ) =
      inclusionMatrix n k * (inclusionMatrix n k).transpose -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ) := by
  ext s t
  rw [negative_lap_entry, Matrix.sub_apply, upper_gram_entry]
  by_cases h : s = t
  · subst t
    simp only [SimpleGraph.irrefl, if_false, if_true, Finset.inter_self, s.property,
      Nat.choose_succ_self_right, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    have hdiff : n - k = (n - (k+1)) + 1 := by omega
    rw [hdiff]; push_cast; ring
  · have hi := intersection_lt h
    by_cases ha : (johnson n (k+1)).Adj s t
    · have hc : (s.val ∩ t.val).card = k := by have := (adj_iff_inter_card s t).mp ha; omega
      simp [ha, h, hc, Matrix.scalar_apply]
    · have hlt : (s.val ∩ t.val).card < k := by
        have hh := (adj_iff_inter_card s t).not.mp ha
        omega
      simp [ha, h, Nat.choose_eq_zero_of_lt hlt, Matrix.scalar_apply]

private theorem lower_shift (n k : ℕ) (hk : k+1 ≤ n) :
    -((johnson n k).lapMatrix ℝ) =
      (inclusionMatrix n k).transpose * inclusionMatrix n k -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ) := by
  ext s t
  rw [negative_lap_entry, Matrix.sub_apply, lower_gram_entry n k hk]
  by_cases h : s = t
  · subst t
    have hdiff : n-(k+1) = (n-k)-1 := by omega
    simp only [SimpleGraph.irrefl, if_false, if_true, Finset.union_self, s.property, hdiff,
      Nat.choose_symm (show 1 ≤ n-k by omega), Nat.choose_one_right,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    push_cast; ring
  · have hi := intersection_lt h
    have hu := Finset.card_union_add_card_inter s.val t.val
    rw [s.property,t.property] at hu
    have hu' : (s.val ∪ t.val).card ≤ n := by
      simpa using (Finset.card_le_univ (s.val ∪ t.val))
    by_cases ha : (johnson n k).Adj s t
    · have hh := (adj_iff_inter_card s t).mp ha
      have hc : (s.val ∪ t.val).card = k+1 := by omega
      simp [ha, h, hc, Matrix.scalar_apply]
    · have hh := (adj_iff_inter_card s t).not.mp ha
      have hlt : n-(s.val ∪ t.val).card < n-(k+1) := by omega
      simp [ha, h, Nat.choose_eq_zero_of_lt hlt, Matrix.scalar_apply]

/-- If two operators are shifted rectangular Gram matrices, their characteristic
polynomials differ by the factor for the excess dimension. -/
private theorem shifted_gram_charpoly {U L : Type*} [Fintype U] [Fintype L]
    [DecidableEq U] [DecidableEq L] (B : Matrix U L ℝ) (mu : ℝ)
    (h : Fintype.card L ≤ Fintype.card U) :
    (B * B.transpose - scalar U mu).charpoly =
      (X + C mu) ^ (Fintype.card U - Fintype.card L) *
        (B.transpose * B - scalar L mu).charpoly := by
  rw [charpoly_sub_scalar, charpoly_sub_scalar, charpoly_mul_comm_of_le B B.transpose h]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

/-- The multiplicity and new Johnson eigenvalue follow directly from the two
incidence identities. Each identity refers to the registered Johnson graph. -/
theorem johnson_layer_step (n k : ℕ) (hk : k < n / 2)
    (hu : -((johnson n (k+1)).lapMatrix ℝ) =
      inclusionMatrix n k * (inclusionMatrix n k).transpose -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ))
    (hl : -((johnson n k).lapMatrix ℝ) =
      (inclusionMatrix n k).transpose * inclusionMatrix n k -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ)) :
    (-((johnson n (k+1)).lapMatrix ℝ)).charpoly =
      (X + C (((k+1) * (n-k) : ℕ) : ℝ)) ^ (n.choose (k+1) - n.choose k) *
        (-((johnson n k).lapMatrix ℝ)).charpoly := by
  have hcard : Fintype.card (SubsetOfSize n k) ≤ Fintype.card (SubsetOfSize n (k+1)) := by
    rw [layer_card, layer_card]
    exact Nat.choose_le_succ_of_lt_half_left hk
  rw [hu, hl]
  simpa only [layer_card] using shifted_gram_charpoly (inclusionMatrix n k)
    (((k+1) * (n-k) : ℕ) : ℝ) hcard

/-- The recurrence determines the entire lower half, including the multiplicities
and the isolated zero eigenvalue. -/
theorem johnson_product_of_recurrence (n : ℕ) (P : ℕ → ℝ[X]) (hzero : P 0 = X)
    (step : ∀ k, k < n / 2 → P (k+1) =
      (X + C (((k+1) * (n-k) : ℕ) : ℝ)) ^ (n.choose (k+1) - n.choose k) * P k) :
    ∀ k, k ≤ n / 2 → P k = X * ∏ j ∈ Finset.Icc 1 k,
      (X + C ((j * (n+1-j) : ℕ) : ℝ)) ^ (n.choose j - n.choose (j-1)) := by
  intro k
  induction k with
  | zero => intro _; simpa using hzero
  | succ k ih =>
    intro hk
    rw [step k (by omega), ih (by omega), Finset.prod_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_add_right, Nat.add_sub_cancel]
    ring

private def complementLayer (n k : ℕ) (hk : k ≤ n) : SubsetOfSize n k ≃ SubsetOfSize n (n-k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]⟩
  invFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv s := Subtype.ext (compl_compl s.val)

private theorem complement_sdiff {n : ℕ} (s t : Finset (Fin n)) : sᶜ \ tᶜ = t \ s := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_compl]
  tauto

private theorem complement_charpoly (n k : ℕ) (hk : k ≤ n) :
    (-((johnson n k).lapMatrix ℝ)).charpoly =
    (-((johnson n (n-k)).lapMatrix ℝ)).charpoly := by
  let e := complementLayer n k hk
  have hadj (s t : SubsetOfSize n k) :
      (johnson n (n-k)).Adj (e s) (e t) ↔ (johnson n k).Adj s t := by
    change ((s.valᶜ \ t.valᶜ).card = 1 ∧ (t.valᶜ \ s.valᶜ).card = 1) ↔ _
    rw [complement_sdiff, complement_sdiff]
    exact and_comm
  have mat : Matrix.reindex e.symm e.symm (-((johnson n (n-k)).lapMatrix ℝ)) =
      -((johnson n k).lapMatrix ℝ) := by
    ext s t
    change (-((johnson n (n-k)).lapMatrix ℝ)) (e s) (e t) = _
    simp only [negative_lap_entry, hadj, e.injective.eq_iff, Nat.sub_sub_self hk,
      Nat.mul_comm (n-k) k]
  rw [← mat, Matrix.charpoly_reindex]

private theorem zero_layer (n : ℕ) : (-((johnson n 0).lapMatrix ℝ)).charpoly = X := by
  have hm : -((johnson n 0).lapMatrix ℝ) = 0 := by
    ext s t
    have h : s = t := Subtype.ext
      ((Finset.card_eq_zero.mp s.property).trans (Finset.card_eq_zero.mp t.property).symm)
    subst t
    change (-((johnson n 0).lapMatrix ℝ)) s s = 0
    rw [negative_lap_entry]
    simp
  rw [hm, Matrix.charpoly_zero, layer_card]
  simp

theorem johnson_spectrum (n k : ℕ) (hk : k ≤ n) :
    (-((johnson n k).lapMatrix ℝ)).charpoly =
      X * ∏ j ∈ Finset.Icc 1 (min k (n-k)),
        (X + C ((j * (n+1-j) : ℕ) : ℝ)) ^ (n.choose j - n.choose (j-1)) := by
  have lower := johnson_product_of_recurrence n
    (fun j => (-((johnson n j).lapMatrix ℝ)).charpoly) (zero_layer n)
    (fun j hj => johnson_layer_step n j hj (upper_shift n j (by omega)) (lower_shift n j (by omega)))
  by_cases h : k ≤ n / 2
  · rw [min_eq_left (by omega)]
    exact lower k h
  · rw [min_eq_right (by omega), complement_charpoly n k hk]
    exact lower (n-k) (by omega)

end SpanningTreeFormulas

theorem OMA.solution : OMA.R_mo_506164_R1.H3 := by
  intro n k _ hk
  exact SpanningTreeFormulas.johnson_spectrum n k hk
