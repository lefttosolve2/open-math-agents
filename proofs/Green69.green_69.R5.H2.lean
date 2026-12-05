import OMAReductions.R_Green69_green_69_R5

-- Credit: @wqty123

/-!
First counting inequality helpers.
-/

open scoped Finset Classical
open Green69

noncomputable section

private abbrev Pt := ℝ × ℝ
private abbrev Tr := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

private def fibC (T : Finset Tr) (c : Pt) : Finset Tr :=
  T.filter fun t => t.2.2 = c

private def collT (T : Finset Tr) : Finset (Tr × Tr) :=
  (T ×ˢ T).filter fun x => x.1.2.2 = x.2.2.2

private lemma triple_eta (t : Tr) : t = (t.1, t.2.1, t.2.2) :=
  Prod.ext rfl (Prod.ext rfl rfl)

private lemma fib_spec {T : Finset Tr} {t c} : t ∈ fibC T c ↔ t ∈ T ∧ t.2.2 = c := by
  simp [fibC]

lemma collT_card_eq_sum_sq (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃)) :
    (collT T).card = ∑ c ∈ A₃, (fibC T c).card ^ 2 := by
  classical
  have hmap : (collT T : Set (Tr × Tr)).MapsTo (fun x => x.1.2.2) (A₃ : Set Pt) := by
    intro x hx
    have hxT : x.1 ∈ T := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have hxmem := hTsub hxT
    simp only [Finset.mem_coe, Finset.mem_product] at hxmem ⊢
    exact hxmem.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hset : ((collT T).filter fun x => x.1.2.2 = c) = fibC T c ×ˢ fibC T c := by
    ext x
    simp [collT, fibC]
    constructor <;> intro h <;> aesop
  rw [hset, Finset.card_product, pow_two]

lemma T_sq_le_A3_mul_collT (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃)) :
    T.card ^ 2 ≤ A₃.card * (collT T).card := by
  classical
  have hmap : (T : Set Tr).MapsTo (fun t => t.2.2) (A₃ : Set Pt) := by
    intro t ht
    have hmem := hTsub ht
    simp only [Finset.mem_coe, Finset.mem_product] at hmem ⊢
    exact hmem.2.2
  have hT : T.card = ∑ c ∈ A₃, (fibC T c).card := by
    simpa [fibC] using Finset.card_eq_sum_card_fiberwise hmap
  calc
    T.card ^ 2 = (∑ c ∈ A₃, (fibC T c).card) ^ 2 := by rw [hT]
    _ ≤ A₃.card * ∑ c ∈ A₃, (fibC T c).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = A₃.card * (collT T).card := by rw [collT_card_eq_sum_sq A₁ A₂ A₃ T hTsub]

lemma collT_card_split (T : Finset Tr) :
    (collT T).card =
      ((T.offDiag).filter fun x => x.1.2.2 = x.2.2.2).card + T.card := by
  classical
  let p : Tr × Tr → Prop := fun x => x.1.2.2 = x.2.2.2
  have hdiagfilter : T.diag.filter p = T.diag := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have hd := Finset.mem_diag.mp hx
    dsimp [p]
    rw [hd.2]
  have hset : collT T = (T.offDiag.filter p) ∪ T.diag := by
    rw [collT, ← Finset.diag_union_offDiag T, Finset.filter_union, hdiagfilter,
      Finset.union_comm]
  rw [hset]
  have hdisj : Disjoint (T.offDiag.filter p) T.diag := by
    rw [Finset.disjoint_left]
    intro x hxoff hxdiag
    have ho := Finset.mem_filter.mp hxoff
    have hd := Finset.mem_diag.mp hxdiag
    exact (Finset.mem_offDiag.mp ho.1).2.2 hd.2
  rw [Finset.card_union_of_disjoint hdisj, Finset.diag_card]

private def Q2G (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    Finset ((Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)

lemma offCollision_card_le_Q2 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (huniqA : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    ((T.offDiag).filter fun x => x.1.2.2 = x.2.2.2).card ≤ (Q2G A₁ A₂ A₃ T).card := by
  classical
  let f : Tr × Tr → (Pt × Pt) × (Pt × Pt) :=
    fun x => ((x.1.1, x.1.2.1), (x.2.1, x.2.2.1))
  let D : Finset (Tr × Tr) := T.offDiag.filter fun x => x.1.2.2 = x.2.2.2
  have hmaps : Set.MapsTo f (D : Set (Tr × Tr)) ((Q2G A₁ A₂ A₃ T : Finset _) : Set _) := by
    intro x hx
    have hxD := Finset.mem_filter.mp hx
    have hxoff := Finset.mem_offDiag.mp hxD.1
    have hx1T : x.1 ∈ T := hxoff.1
    have hx2T : x.2 ∈ T := hxoff.2.1
    have hxne : x.1 ≠ x.2 := hxoff.2.2
    have hc12 : x.1.2.2 = x.2.2.2 := hxD.2
    have hx1mem := hTsub hx1T
    have hx2mem := hTsub hx2T
    simp only [Finset.mem_coe, Finset.mem_product] at hx1mem hx2mem
    have hx1Texp : (x.1.1, x.1.2.1, x.1.2.2) ∈ T := triple_eta x.1 ▸ hx1T
    have hx2Texp : (x.2.1, x.2.2.1, x.2.2.2) ∈ T := triple_eta x.2 ▸ hx2T
    have ha_ne : x.1.1 ≠ x.2.1 := by
      intro ha
      have hb : x.1.2.1 = x.2.2.1 := by
        exact huniqB x.1.1 x.1.2.1 x.2.2.1 x.1.2.2
          hx1Texp (by simpa [← ha, ← hc12] using hx2Texp)
      have htrip : x.1 = x.2 := by
        exact Prod.ext ha (Prod.ext hb hc12)
      exact hxne htrip
    have hb_ne : x.1.2.1 ≠ x.2.2.1 := by
      intro hb
      have ha : x.1.1 = x.2.1 := by
        exact huniqA x.1.1 x.2.1 x.1.2.1 x.1.2.2
          hx1Texp (by simpa [← hb, ← hc12] using hx2Texp)
      have htrip : x.1 = x.2 := by
        exact Prod.ext ha (Prod.ext hb hc12)
      exact hxne htrip
    have hcA : x.1.2.2 ∈ A₃ := hx1mem.2.2
    simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Q2G]
    exact ⟨⟨⟨hx1mem.1, hx1mem.2.1⟩, ⟨hx2mem.1, hx2mem.2.1⟩⟩, ha_ne, hb_ne,
      ⟨x.1.2.2, hcA, hx1Texp, by simpa [← hc12] using hx2Texp⟩⟩
  have hinj : Set.InjOn f (D : Set (Tr × Tr)) := by
    intro x hx y hy hxy
    have ha1 : x.1.1 = y.1.1 := congrArg (fun z => z.1.1) hxy
    have hb1 : x.1.2.1 = y.1.2.1 := congrArg (fun z => z.1.2) hxy
    have ha2 : x.2.1 = y.2.1 := congrArg (fun z => z.2.1) hxy
    have hb2 : x.2.2.1 = y.2.2.1 := congrArg (fun z => z.2.2) hxy
    have hx1T : x.1 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hx).1).1
    have hy1T : y.1 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hy).1).1
    have hx2T : x.2 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hx).1).2.1
    have hy2T : y.2 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hy).1).2.1
    have hx1Texp : (x.1.1, x.1.2.1, x.1.2.2) ∈ T := triple_eta x.1 ▸ hx1T
    have hy1Texp : (y.1.1, y.1.2.1, y.1.2.2) ∈ T := triple_eta y.1 ▸ hy1T
    have hx2Texp : (x.2.1, x.2.2.1, x.2.2.2) ∈ T := triple_eta x.2 ▸ hx2T
    have hy2Texp : (y.2.1, y.2.2.1, y.2.2.2) ∈ T := triple_eta y.2 ▸ hy2T
    have hc1 : x.1.2.2 = y.1.2.2 := by
      exact huniqC x.1.1 x.1.2.1 x.1.2.2 y.1.2.2
        hx1Texp (by simpa [ha1, hb1] using hy1Texp)
    have hc2 : x.2.2.2 = y.2.2.2 := by
      exact huniqC x.2.1 x.2.2.1 x.2.2.2 y.2.2.2
        hx2Texp (by simpa [ha2, hb2] using hy2Texp)
    have ht1 : x.1 = y.1 := Prod.ext ha1 (Prod.ext hb1 hc1)
    have ht2 : x.2 = y.2 := Prod.ext ha2 (Prod.ext hb2 hc2)
    exact Prod.ext ht1 ht2
  exact Finset.card_le_card_of_injOn f hmaps hinj

lemma first_counting_inequality (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (huniqA : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    T.card ^ 2 ≤ A₃.card * ((Q2G A₁ A₂ A₃ T).card + T.card) := by
  have hcauchy := T_sq_le_A3_mul_collT A₁ A₂ A₃ T hTsub
  rw [collT_card_split T] at hcauchy
  have hinj := offCollision_card_le_Q2 A₁ A₂ A₃ T hTsub huniqC huniqB huniqA
  exact hcauchy.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hinj _))


private def sbbG (A₁ A₃ : Finset (ℝ × ℝ)) (T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (b₁ b₂ : ℝ × ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧
    ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)

private def W1G (A₁ A₂ A₃ : Finset (ℝ × ℝ)) (T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : ℕ :=
  ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then
    (sbbG A₁ A₃ T b₁ b₂).card * ((sbbG A₁ A₃ T b₁ b₂).card - 1) else 0

private def wG (A₁ A₂ A₃ : Finset (ℝ × ℝ)) (T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (q : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) : ℕ :=
  ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧
    q.1 ∈ sbbG A₁ A₃ T b.1 b.2 ∧ q.2 ∈ sbbG A₁ A₃ T b.1 b.2)).card

private def S4G (A₁ A₂ A₃ : Finset (ℝ × ℝ)) (T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    Finset (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
  ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < wG A₁ A₂ A₃ T q)

private def EG (A₁ A₂ A₃ : Finset (ℝ × ℝ)) (T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : ℕ :=
  ∑ q ∈ S4G A₁ A₂ A₃ T, wG A₁ A₂ A₃ T q * (wG A₁ A₂ A₃ T q - 1)

private lemma nat_sq_eq (n : ℕ) : n ^ 2 = n * (n - 1) + n := by
  cases n with
  | zero => rfl
  | succ n =>
      simp only [Nat.succ_sub_one]
      ring

private lemma nat_mul_sub_one (n : ℕ) : n * (n - 1) = n * n - n := by
  rw [Nat.mul_sub, mul_one]

private lemma qfiber_eq_offDiag (A₁ A₃ : Finset (ℝ × ℝ))
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (b : (ℝ × ℝ) × (ℝ × ℝ))
    (hb : b.1 ≠ b.2) :
    let Q : Finset (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      (A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)
    let r : ((ℝ × ℝ) × (ℝ × ℝ)) →
        (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) → Prop :=
      fun b q => b.1 ≠ b.2 ∧ q.1 ≠ q.2 ∧
        q.1 ∈ sbbG A₁ A₃ T b.1 b.2 ∧ q.2 ∈ sbbG A₁ A₃ T b.1 b.2
    Q.bipartiteAbove r b = (sbbG A₁ A₃ T b.1 b.2).offDiag := by
  intro Q r
  ext q
  simp [Finset.mem_bipartiteAbove, r, Finset.mem_offDiag, hb, sbbG]
  constructor <;> intro h <;> aesop

lemma W1G_sq_le (A₁ A₂ A₃ : Finset (ℝ × ℝ))
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    W1G A₁ A₂ A₃ T ^ 2 ≤
      (S4G A₁ A₂ A₃ T).card * (EG A₁ A₂ A₃ T + W1G A₁ A₂ A₃ T) := by
  classical
  let B : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := A₂ ×ˢ A₂
  let Q : Finset (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    (A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)
  let r : ((ℝ × ℝ) × (ℝ × ℝ)) →
      (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) → Prop :=
    fun b q => b.1 ≠ b.2 ∧ q.1 ≠ q.2 ∧
      q.1 ∈ sbbG A₁ A₃ T b.1 b.2 ∧ q.2 ∈ sbbG A₁ A₃ T b.1 b.2
  have hfiber_card (b : (ℝ × ℝ) × (ℝ × ℝ)) :
      (Q.bipartiteAbove r b).card =
        if b.1 ≠ b.2 then
          (sbbG A₁ A₃ T b.1 b.2).card * ((sbbG A₁ A₃ T b.1 b.2).card - 1) else 0 := by
    by_cases hb : b.1 ≠ b.2
    · rw [if_pos hb, qfiber_eq_offDiag A₁ A₃ T b hb, Finset.offDiag_card,
        nat_mul_sub_one]
    · rw [if_neg hb]
      have hempty : Q.bipartiteAbove r b = ∅ := by
        ext q
        simp [Finset.mem_bipartiteAbove, r, hb]
      rw [hempty]
      simp
  have hleft : W1G A₁ A₂ A₃ T = ∑ b ∈ B, (Q.bipartiteAbove r b).card := by
    unfold W1G B
    rw [← Finset.sum_product A₂ A₂ (fun b => if b.1 ≠ b.2 then (sbbG A₁ A₃ T b.1 b.2).card * ((sbbG A₁ A₃ T b.1 b.2).card - 1) else 0)]
    exact Finset.sum_congr rfl fun b hb => (hfiber_card b).symm
  have hdouble :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := r) (s := B) (t := Q)
  have hW : W1G A₁ A₂ A₃ T = ∑ q ∈ Q, (B.bipartiteBelow r q).card :=
    hleft.trans hdouble
  have hbelow_eq_w (q : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))
      (hq : q.1 ≠ q.2) :
      (B.bipartiteBelow r q).card = wG A₁ A₂ A₃ T q := by
    congr 1
    ext b
    simp [Finset.mem_bipartiteBelow, r, wG, hq, B, and_assoc]
  have hsumS4below :
      (∑ q ∈ S4G A₁ A₂ A₃ T, (B.bipartiteBelow r q).card) =
        ∑ q ∈ Q, (B.bipartiteBelow r q).card := by
    refine Finset.sum_subset (fun q hq => (Finset.mem_filter.mp hq).1) ?_
    intro q hqQ hnS
    by_cases hqneq : q.1 ≠ q.2
    · by_cases hw : 0 < wG A₁ A₂ A₃ T q
      · exfalso
        apply hnS
        have hqprod : q ∈ ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)) := by simpa [Q] using hqQ
        simp [S4G, hqprod, hqneq, hw]
      · have hz : wG A₁ A₂ A₃ T q = 0 := Nat.eq_zero_of_not_pos hw
        rw [hbelow_eq_w q hqneq, hz]
    · have hempty : B.bipartiteBelow r q = ∅ := by
        ext b
        simp [Finset.mem_bipartiteBelow, r, hqneq]
      rw [hempty]
      simp
  have hW4 : W1G A₁ A₂ A₃ T = ∑ q ∈ S4G A₁ A₂ A₃ T, wG A₁ A₂ A₃ T q := by
    rw [hW, ← hsumS4below]
    exact Finset.sum_congr rfl fun q hq =>
      hbelow_eq_w q (Finset.mem_filter.mp hq).2.1
  calc
    W1G A₁ A₂ A₃ T ^ 2 = (∑ q ∈ S4G A₁ A₂ A₃ T, wG A₁ A₂ A₃ T q) ^ 2 := by rw [hW4]
    _ ≤ (S4G A₁ A₂ A₃ T).card * ∑ q ∈ S4G A₁ A₂ A₃ T, (wG A₁ A₂ A₃ T q) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = (S4G A₁ A₂ A₃ T).card * (EG A₁ A₂ A₃ T + W1G A₁ A₂ A₃ T) := by
      congr 1
      calc
        ∑ q ∈ S4G A₁ A₂ A₃ T, (wG A₁ A₂ A₃ T q) ^ 2
            = ∑ q ∈ S4G A₁ A₂ A₃ T,
              (wG A₁ A₂ A₃ T q * (wG A₁ A₂ A₃ T q - 1) + wG A₁ A₂ A₃ T q) :=
          Finset.sum_congr rfl fun q hq => nat_sq_eq _
        _ = (∑ q ∈ S4G A₁ A₂ A₃ T,
              wG A₁ A₂ A₃ T q * (wG A₁ A₂ A₃ T q - 1)) +
            ∑ q ∈ S4G A₁ A₂ A₃ T, wG A₁ A₂ A₃ T q := Finset.sum_add_distrib
        _ = EG A₁ A₂ A₃ T + W1G A₁ A₂ A₃ T := by rw [EG, ← hW4]

private def bpOf (p : (Pt × Pt) × (Pt × Pt)) : Pt × Pt := (p.1.2, p.2.2)

private def q2fiber (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) (b : Pt × Pt) :
    Finset ((Pt × Pt) × (Pt × Pt)) :=
  (Q2G A₁ A₂ A₃ T).filter fun p => bpOf p = b

lemma q2fiber_card_eq_sbb (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (b : Pt × Pt) (hbA : b ∈ A₂ ×ˢ A₂) (hb : b.1 ≠ b.2) :
    (q2fiber A₁ A₂ A₃ T b).card = (sbbG A₁ A₃ T b.1 b.2).card := by
  classical
  apply le_antisymm
  · let f : (Pt × Pt) × (Pt × Pt) → Pt × Pt := fun p => (p.1.1, p.2.1)
    have hmaps : Set.MapsTo f (q2fiber A₁ A₂ A₃ T b : Set _)
        ((sbbG A₁ A₃ T b.1 b.2 : Finset _) : Set _) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hq := Finset.mem_filter.mp hp'.1
      have hbp : bpOf p = b := hp'.2
      have hp1 : p.1.2 = b.1 := by simpa [bpOf] using congrArg Prod.fst hbp
      have hp2 : p.2.2 = b.2 := by simpa [bpOf] using congrArg Prod.snd hbp
      simp only [Finset.mem_product] at hq
      simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, sbbG]
      exact ⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2.1, by simpa [hp1, hp2] using hq.2.2.2⟩
    have hinj : Set.InjOn f (q2fiber A₁ A₂ A₃ T b : Set _) := by
      intro p hp q hq hpq
      have hpb := (Finset.mem_filter.mp hp).2
      have hqb := (Finset.mem_filter.mp hq).2
      have ha1 : p.1.1 = q.1.1 := by simpa [f] using congrArg Prod.fst hpq
      have ha2 : p.2.1 = q.2.1 := by simpa [f] using congrArg Prod.snd hpq
      have hb1 : p.1.2 = q.1.2 := by
        have hp1 : p.1.2 = b.1 := by simpa [bpOf] using congrArg Prod.fst hpb
        have hq1 : q.1.2 = b.1 := by simpa [bpOf] using congrArg Prod.fst hqb
        rw [hp1, hq1]
      have hb2 : p.2.2 = q.2.2 := by
        have hp2 : p.2.2 = b.2 := by simpa [bpOf] using congrArg Prod.snd hpb
        have hq2 : q.2.2 = b.2 := by simpa [bpOf] using congrArg Prod.snd hqb
        rw [hp2, hq2]
      exact Prod.ext (Prod.ext ha1 hb1) (Prod.ext ha2 hb2)
    exact Finset.card_le_card_of_injOn f hmaps hinj
  · let g : Pt × Pt → (Pt × Pt) × (Pt × Pt) := fun u => ((u.1, b.1), (u.2, b.2))
    have hmaps : Set.MapsTo g ((sbbG A₁ A₃ T b.1 b.2 : Finset _) : Set _)
        (q2fiber A₁ A₂ A₃ T b : Set _) := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have huA := Finset.mem_product.mp hu'.1
      obtain ⟨huane, c, hcA, hc1, hc2⟩ := hu'.2
      change g u ∈ q2fiber A₁ A₂ A₃ T b
      rw [q2fiber, Finset.mem_filter]
      constructor
      · rw [Q2G, Finset.mem_filter]
        constructor
        · simp only [g, Finset.mem_product]
          have hbA' := Finset.mem_product.mp hbA
          exact ⟨⟨huA.1, hbA'.1⟩, ⟨huA.2, hbA'.2⟩⟩
        · exact ⟨huane, hb, c, hcA, hc1, hc2⟩
      · rfl
    have hinj : Set.InjOn g ((sbbG A₁ A₃ T b.1 b.2 : Finset _) : Set _) := by
      intro u hu v hv huv
      have h1 : u.1 = v.1 := congrArg (fun z => z.1.1) huv
      have h2 : u.2 = v.2 := congrArg (fun z => z.2.1) huv
      exact Prod.ext h1 h2
    exact Finset.card_le_card_of_injOn g hmaps hinj

lemma third_counting_inequality (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    (Q2G A₁ A₂ A₃ T).card ^ 2 ≤
      A₂.card ^ 2 * (W1G A₁ A₂ A₃ T + (Q2G A₁ A₂ A₃ T).card) := by
  classical
  let B : Finset (Pt × Pt) := A₂ ×ˢ A₂
  let R : Pt × Pt → ℕ := fun b => (q2fiber A₁ A₂ A₃ T b).card
  have hmap : ((Q2G A₁ A₂ A₃ T : Finset _) : Set _).MapsTo bpOf (B : Set _) := by
    intro p hp
    have hq := Finset.mem_filter.mp hp
    have hpprod := Finset.mem_product.mp hq.1
    have hp1prod := Finset.mem_product.mp hpprod.1
    have hp2prod := Finset.mem_product.mp hpprod.2
    simp only [bpOf, Finset.mem_coe, B, Finset.mem_product]
    exact ⟨hp1prod.2, hp2prod.2⟩
  have hQsum : (Q2G A₁ A₂ A₃ T).card = ∑ b ∈ B, R b := by
    dsimp [R, q2fiber]
    exact Finset.card_eq_sum_card_fiberwise hmap
  have hR_zero (b : Pt × Pt) (hb : ¬ b.1 ≠ b.2) : R b = 0 := by
    have hempty : q2fiber A₁ A₂ A₃ T b = ∅ := by
      ext p
      simp only [q2fiber, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro hp
      have hq := Finset.mem_filter.mp hp.1
      have hbpeq : bpOf p = b := hp.2
      have hp1 : p.1.2 = b.1 := by simpa [bpOf] using congrArg Prod.fst hbpeq
      have hp2 : p.2.2 = b.2 := by simpa [bpOf] using congrArg Prod.snd hbpeq
      have hbneq : b.1 ≠ b.2 := by
        have h := hq.2.2.1
        rwa [hp1, hp2] at h
      exact hb hbneq
    simp [R, hempty]
  have hpoint (b : Pt × Pt) (hbB : b ∈ B) :
      R b ^ 2 =
        (if b.1 ≠ b.2 then
          (sbbG A₁ A₃ T b.1 b.2).card * ((sbbG A₁ A₃ T b.1 b.2).card - 1) else 0) + R b := by
    by_cases hb : b.1 ≠ b.2
    · rw [if_pos hb]
      have hEq := q2fiber_card_eq_sbb A₁ A₂ A₃ T b hbB hb
      dsimp [R] at hEq ⊢
      rw [hEq]
      exact nat_sq_eq _
    · rw [if_neg hb, hR_zero b hb]
      simp
  have hsumsq : (∑ b ∈ B, R b ^ 2) = W1G A₁ A₂ A₃ T + (Q2G A₁ A₂ A₃ T).card := by
    calc
      (∑ b ∈ B, R b ^ 2)
          = ∑ b ∈ B,
            ((if b.1 ≠ b.2 then
              (sbbG A₁ A₃ T b.1 b.2).card * ((sbbG A₁ A₃ T b.1 b.2).card - 1) else 0) + R b) :=
        Finset.sum_congr rfl hpoint
      _ = (∑ b ∈ B,
            if b.1 ≠ b.2 then
              (sbbG A₁ A₃ T b.1 b.2).card * ((sbbG A₁ A₃ T b.1 b.2).card - 1) else 0) +
          ∑ b ∈ B, R b := Finset.sum_add_distrib
      _ = W1G A₁ A₂ A₃ T + (Q2G A₁ A₂ A₃ T).card := by
        have hWprod : W1G A₁ A₂ A₃ T =
            ∑ b ∈ B, if b.1 ≠ b.2 then
              (sbbG A₁ A₃ T b.1 b.2).card * ((sbbG A₁ A₃ T b.1 b.2).card - 1) else 0 := by
          unfold W1G B
          rw [← Finset.sum_product A₂ A₂ (fun b => if b.1 ≠ b.2 then
            (sbbG A₁ A₃ T b.1 b.2).card * ((sbbG A₁ A₃ T b.1 b.2).card - 1) else 0)]
        rw [hWprod, ← hQsum]
  calc
    (Q2G A₁ A₂ A₃ T).card ^ 2 = (∑ b ∈ B, R b) ^ 2 := by rw [hQsum]
    _ ≤ B.card * ∑ b ∈ B, R b ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = A₂.card ^ 2 * (W1G A₁ A₂ A₃ T + (Q2G A₁ A₂ A₃ T).card) := by
      have hBcard : B.card = A₂.card ^ 2 := by simp [B, pow_two]
      rw [hsumsq, hBcard]

private def otriples {α : Type*} [DecidableEq α] (F : Finset α) : Finset (α × α × α) :=
  (F ×ˢ (F ×ˢ F)).filter fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2

lemma card_otriples {α : Type*} [DecidableEq α] (F : Finset α) :
    (otriples F).card = F.card * (F.card - 1) * (F.card - 2) := by
  classical
  have hmap : (otriples F : Set (α × α × α)).MapsTo (fun x => x.1) (F : Set α) := by
    intro x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfiber (t : α) (ht : t ∈ F) :
      ((otriples F).filter fun x => x.1 = t).card = (F.card - 1) * (F.card - 2) := by
    let emb : α × α → α × α × α := fun yz => (t, yz)
    have hset : (otriples F).filter (fun x => x.1 = t) =
        ((F.erase t).offDiag).image emb := by
      ext x
      simp only [otriples, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Finset.mem_offDiag, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨hx1F, hx2mem⟩, hne12, hne13, hne23⟩, hx1eq⟩
        subst hx1eq
        exact ⟨x.2, ⟨⟨hne12.symm, hx2mem.1⟩, ⟨hne13.symm, hx2mem.2⟩, hne23⟩, rfl⟩
      · rintro ⟨yz, ⟨⟨hyz1F, hyz1ne⟩, ⟨hyz2F, hyz2ne⟩, hyzne⟩, hxeq⟩
        subst hxeq
        exact ⟨⟨⟨ht, ⟨hyz1ne, hyz2ne⟩⟩, hyz1F.symm, hyz2F.symm, hyzne⟩, rfl⟩
    rw [hset]
    have hinj : Function.Injective emb := by
      intro x y hxy
      exact congrArg Prod.snd hxy
    rw [Finset.card_image_of_injective _ hinj, Finset.offDiag_card,
      Finset.card_erase_of_mem ht, ← nat_mul_sub_one]
    congr 1
  calc
    (∑ x ∈ F, ((otriples F).filter fun y => y.1 = x).card)
        = ∑ _x ∈ F, (F.card - 1) * (F.card - 2) :=
      Finset.sum_congr rfl hfiber
    _ = F.card * ((F.card - 1) * (F.card - 2)) :=
      Finset.sum_const_nat fun _t _ht => rfl
    _ = F.card * (F.card - 1) * (F.card - 2) := by rw [mul_assoc]

private def coll3T (T : Finset Tr) : Finset (Tr × Tr × Tr) :=
  (T ×ˢ (T ×ˢ T)).filter fun x =>
    x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
    x.1.2.2 = x.2.1.2.2 ∧ x.1.2.2 = x.2.2.2.2

private def Q3G (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    Finset ((Pt × Pt) × (Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
    p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
    p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
    ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧
      (p.2.2.1, p.2.2.2, c) ∈ T)

lemma coll3T_card_eq_sum_falling (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃)) :
    (coll3T T).card =
      ∑ c ∈ A₃, (fibC T c).card * ((fibC T c).card - 1) * ((fibC T c).card - 2) := by
  classical
  have hmap : (coll3T T : Set (Tr × Tr × Tr)).MapsTo (fun x => x.1.2.2) (A₃ : Set Pt) := by
    intro x hx
    have hxT : x.1 ∈ T := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have hxmem := hTsub hxT
    simp only [Finset.mem_coe, Finset.mem_product] at hxmem ⊢
    exact hxmem.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hset : (coll3T T).filter (fun x => x.1.2.2 = c) = otriples (fibC T c) := by
    ext x
    simp [coll3T, otriples, fibC]
    constructor <;> intro h <;> aesop
  rw [hset, card_otriples]

lemma ne_ab_of_ne_same_c (T : Finset Tr)
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (huniqA : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂)
    {t u : Tr} (ht : t ∈ T) (hu : u ∈ T) (hc : t.2.2 = u.2.2) (hne : t ≠ u) :
    t.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 := by
  have htexp : (t.1, t.2.1, t.2.2) ∈ T := triple_eta t ▸ ht
  have huexp : (u.1, u.2.1, u.2.2) ∈ T := triple_eta u ▸ hu
  constructor
  · intro ha
    have hb : t.2.1 = u.2.1 := by
      exact huniqB t.1 t.2.1 u.2.1 t.2.2 htexp (by simpa [← ha, ← hc] using huexp)
    exact hne (Prod.ext ha (Prod.ext hb hc))
  · intro hb
    have ha : t.1 = u.1 := by
      exact huniqA t.1 u.1 t.2.1 t.2.2 htexp (by simpa [← hb, ← hc] using huexp)
    exact hne (Prod.ext ha (Prod.ext hb hc))

lemma coll3T_card_le_Q3 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (huniqA : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    (coll3T T).card ≤ (Q3G A₁ A₂ A₃ T).card := by
  classical
  let f : Tr × Tr × Tr → (Pt × Pt) × (Pt × Pt) × (Pt × Pt) :=
    fun x => ((x.1.1, x.1.2.1),
      ((x.2.1.1, x.2.1.2.1), (x.2.2.1, x.2.2.2.1)))
  have hmaps : Set.MapsTo f (coll3T T : Set _) ((Q3G A₁ A₂ A₃ T : Finset _) : Set _) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxprod := Finset.mem_product.mp hx'.1
    have hx1T : x.1 ∈ T := hxprod.1
    have hx2prod := Finset.mem_product.mp hxprod.2
    have hx21T : x.2.1 ∈ T := hx2prod.1
    have hx22T : x.2.2 ∈ T := hx2prod.2
    obtain ⟨hne12, hne13, hne23, hc12, hc13⟩ := hx'.2
    have hx1mem := hTsub hx1T
    have hx21mem := hTsub hx21T
    have hx22mem := hTsub hx22T
    simp only [Finset.mem_coe, Finset.mem_product] at hx1mem hx21mem hx22mem
    have hn12 := ne_ab_of_ne_same_c T huniqB huniqA hx1T hx21T hc12 hne12
    have hn13 := ne_ab_of_ne_same_c T huniqB huniqA hx1T hx22T hc13 hne13
    have hc23 : x.2.1.2.2 = x.2.2.2.2 := by rw [← hc12, hc13]
    have hn23 := ne_ab_of_ne_same_c T huniqB huniqA hx21T hx22T hc23 hne23
    simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Q3G]
    refine ⟨⟨⟨hx1mem.1, hx1mem.2.1⟩, ⟨⟨hx21mem.1, hx21mem.2.1⟩,
      ⟨hx22mem.1, hx22mem.2.1⟩⟩⟩, hn12.1, hn13.1, hn23.1, hn12.2, hn13.2, hn23.2,
      ⟨x.1.2.2, hx1mem.2.2, triple_eta x.1 ▸ hx1T,
        by simpa [hc12] using triple_eta x.2.1 ▸ hx21T,
        by simpa [hc13] using triple_eta x.2.2 ▸ hx22T⟩⟩
  have hinj : Set.InjOn f (coll3T T : Set _) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxprod := Finset.mem_product.mp hx'.1
    have hyprod := Finset.mem_product.mp hy'.1
    have hx2prod := Finset.mem_product.mp hxprod.2
    have hy2prod := Finset.mem_product.mp hyprod.2
    have hx1T : x.1 ∈ T := hxprod.1
    have hx21T : x.2.1 ∈ T := hx2prod.1
    have hx22T : x.2.2 ∈ T := hx2prod.2
    have hy1T : y.1 ∈ T := hyprod.1
    have hy21T : y.2.1 ∈ T := hy2prod.1
    have hy22T : y.2.2 ∈ T := hy2prod.2
    have ha1 : x.1.1 = y.1.1 := congrArg (fun z => z.1.1) hxy
    have hb1 : x.1.2.1 = y.1.2.1 := congrArg (fun z => z.1.2) hxy
    have ha21 : x.2.1.1 = y.2.1.1 := congrArg (fun z => z.2.1.1) hxy
    have hb21 : x.2.1.2.1 = y.2.1.2.1 := congrArg (fun z => z.2.1.2) hxy
    have ha22 : x.2.2.1 = y.2.2.1 := congrArg (fun z => z.2.2.1) hxy
    have hb22 : x.2.2.2.1 = y.2.2.2.1 := congrArg (fun z => z.2.2.2) hxy
    have hc1 : x.1.2.2 = y.1.2.2 := by
      exact huniqC x.1.1 x.1.2.1 x.1.2.2 y.1.2.2
        (triple_eta x.1 ▸ hx1T) (by simpa [ha1, hb1] using triple_eta y.1 ▸ hy1T)
    have hc21 : x.2.1.2.2 = y.2.1.2.2 := by
      exact huniqC x.2.1.1 x.2.1.2.1 x.2.1.2.2 y.2.1.2.2
        (triple_eta x.2.1 ▸ hx21T) (by simpa [ha21, hb21] using triple_eta y.2.1 ▸ hy21T)
    have hc22 : x.2.2.2.2 = y.2.2.2.2 := by
      exact huniqC x.2.2.1 x.2.2.2.1 x.2.2.2.2 y.2.2.2.2
        (triple_eta x.2.2 ▸ hx22T) (by simpa [ha22, hb22] using triple_eta y.2.2 ▸ hy22T)
    have ht1 : x.1 = y.1 := Prod.ext ha1 (Prod.ext hb1 hc1)
    have ht21 : x.2.1 = y.2.1 := Prod.ext ha21 (Prod.ext hb21 hc21)
    have ht22 : x.2.2 = y.2.2 := Prod.ext ha22 (Prod.ext hb22 hc22)
    exact Prod.ext ht1 (Prod.ext ht21 ht22)
  exact Finset.card_le_card_of_injOn f hmaps hinj

lemma fibC_card_le_A1 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) (c : Pt)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂) :
    (fibC T c).card ≤ A₁.card := by
  classical
  let f : Tr → Pt := fun t => t.1
  have hmaps : Set.MapsTo f (fibC T c : Set _) ((A₁ : Finset Pt) : Set _) := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_filter.mp ht).1
    have hmem := hTsub htT
    simp only [f, Finset.mem_coe, Finset.mem_product] at hmem ⊢
    exact hmem.1
  have hinj : Set.InjOn f (fibC T c : Set _) := by
    intro t ht u hu htu
    have htT : t ∈ T := (Finset.mem_filter.mp ht).1
    have huT : u ∈ T := (Finset.mem_filter.mp hu).1
    have htc : t.2.2 = c := (Finset.mem_filter.mp ht).2
    have huc : u.2.2 = c := (Finset.mem_filter.mp hu).2
    have htexp : (t.1, t.2.1, t.2.2) ∈ T := triple_eta t ▸ htT
    have huexp : (u.1, u.2.1, u.2.2) ∈ T := triple_eta u ▸ huT
    have hcu : u.2.2 = t.2.2 := huc.trans htc.symm
    have ha : t.1 = u.1 := by simpa [f] using htu
    have hb : t.2.1 = u.2.1 := by
      exact huniqB t.1 t.2.1 u.2.1 t.2.2 htexp
        (by simpa [← ha, hcu] using huexp)
    have hc : t.2.2 = u.2.2 := hcu.symm
    exact Prod.ext htu (Prod.ext hb hc)
  exact Finset.card_le_card_of_injOn f hmaps hinj

lemma nat_cube_eq (n : ℕ) :
    n ^ 3 = n * (n - 1) * (n - 2) + 3 * (n * (n - 1)) + n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
        simp only [Nat.succ_sub_one]
        have h2 : n + 1 + 1 - 2 = n := by omega
        rw [h2]
        ring

lemma three_mul_pred_mul_add_le (a t : ℕ) (ha : 1 ≤ a) :
    3 * ((a - 1) * t) + t ≤ 3 * (a * t) := by
  have h : (a - 1) * t + t = a * t := by
    calc
      (a - 1) * t + t = (a - 1) * t + 1 * t := by rw [one_mul]
      _ = ((a - 1) + 1) * t := by rw [Nat.add_mul]
      _ = a * t := by rw [Nat.sub_add_cancel ha]
  nlinarith

lemma second_counting_inequality (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hTsub : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (huniqC : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (huniqB : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (huniqA : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    T.card ^ 3 ≤
      A₃.card ^ 2 * ((Q3G A₁ A₂ A₃ T).card + 3 * A₁.card * T.card) := by
  classical
  let r : Pt → ℕ := fun c => (fibC T c).card
  have hmap : (T : Set Tr).MapsTo (fun t => t.2.2) (A₃ : Set Pt) := by
    intro t ht
    have hmem := hTsub ht
    simp only [Finset.mem_coe, Finset.mem_product] at hmem ⊢
    exact hmem.2.2
  have hT : T.card = ∑ c ∈ A₃, r c := by
    simpa [r, fibC] using Finset.card_eq_sum_card_fiberwise hmap
  have hpower : T.card ^ 3 ≤ A₃.card ^ 2 * ∑ c ∈ A₃, r c ^ 3 := by
    rw [hT]
    exact pow_sum_le_card_mul_sum_pow (s := A₃) (f := r)
      (by intro c hc; exact Nat.zero_le _) 2
  have hdecomp :
      (∑ c ∈ A₃, r c ^ 3) =
        (∑ c ∈ A₃, r c * (r c - 1) * (r c - 2)) +
          3 * (∑ c ∈ A₃, r c * (r c - 1)) + T.card := by
    calc
      (∑ c ∈ A₃, r c ^ 3)
          = ∑ c ∈ A₃,
            (r c * (r c - 1) * (r c - 2) + 3 * (r c * (r c - 1)) + r c) :=
        Finset.sum_congr rfl fun c hc => nat_cube_eq (r c)
      _ = (∑ c ∈ A₃, r c * (r c - 1) * (r c - 2)) +
            (∑ c ∈ A₃, 3 * (r c * (r c - 1))) + ∑ c ∈ A₃, r c := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ c ∈ A₃, r c * (r c - 1) * (r c - 2)) +
            3 * (∑ c ∈ A₃, r c * (r c - 1)) + T.card := by
        rw [← Finset.mul_sum, ← hT]
  have hQ3fall :
      (∑ c ∈ A₃, r c * (r c - 1) * (r c - 2)) ≤ (Q3G A₁ A₂ A₃ T).card := by
    dsimp [r]
    rw [← coll3T_card_eq_sum_falling A₁ A₂ A₃ T hTsub]
    exact coll3T_card_le_Q3 A₁ A₂ A₃ T hTsub huniqC huniqB huniqA
  have hlow :
      (∑ c ∈ A₃, r c * (r c - 1)) ≤ (A₁.card - 1) * T.card := by
    calc
      (∑ c ∈ A₃, r c * (r c - 1)) ≤ ∑ c ∈ A₃, (A₁.card - 1) * r c := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hsub : r c - 1 ≤ A₁.card - 1 := by
          exact Nat.sub_le_sub_right (fibC_card_le_A1 A₁ A₂ A₃ T c hTsub huniqB) 1
        have hmul : (r c - 1) * r c ≤ (A₁.card - 1) * r c :=
          Nat.mul_le_mul_right (r c) hsub
        rwa [mul_comm] at hmul
      _ = (A₁.card - 1) * T.card := by
        rw [← Finset.mul_sum, ← hT]
  have hmoment : (∑ c ∈ A₃, r c ^ 3) ≤
      (Q3G A₁ A₂ A₃ T).card + 3 * A₁.card * T.card := by
    by_cases ht0 : T.card = 0
    · have hTempty : T = ∅ := Finset.card_eq_zero.mp ht0
      have hzero : (∑ c ∈ A₃, r c ^ 3) = 0 := by
        simp [r, fibC, hTempty]
      rw [hzero]
      exact Nat.zero_le _
    · have htpos : 0 < T.card := Nat.pos_of_ne_zero ht0
      obtain ⟨t, htT⟩ := Finset.card_pos.mp htpos
      have htmem := hTsub htT
      simp only [Finset.mem_product] at htmem
      have ha1pos : 0 < A₁.card := Finset.card_pos.mpr ⟨t.1, htmem.1⟩
      have ha1 : 1 ≤ A₁.card := by omega
      have hcor : 3 * ((A₁.card - 1) * T.card) + T.card ≤
          3 * (A₁.card * T.card) :=
        three_mul_pred_mul_add_le A₁.card T.card ha1
      have hmul3 : 3 * (∑ c ∈ A₃, r c * (r c - 1)) ≤
          3 * ((A₁.card - 1) * T.card) :=
        Nat.mul_le_mul_left 3 hlow
      have hnorm : (Q3G A₁ A₂ A₃ T).card + 3 * A₁.card * T.card =
          (Q3G A₁ A₂ A₃ T).card + 3 * (A₁.card * T.card) := by ring
      omega
  exact hpower.trans (Nat.mul_le_mul_left _ hmoment)


open MvPolynomial

private noncomputable def qp : MvPolynomial (Fin 12) ℝ :=
  (X 1 - X 3) * (X 6 - X 4) * (X 8 * X 11 - X 9 * X 10) -
    (X 1 - X 3) * (X 4 * X 7 - X 5 * X 6) * (X 10 - X 8) -
    (X 2 - X 0) * (X 5 - X 7) * (X 8 * X 11 - X 9 * X 10) +
    (X 2 - X 0) * (X 4 * X 7 - X 5 * X 6) * (X 9 - X 11) +
    (X 0 * X 3 - X 1 * X 2) * (X 5 - X 7) * (X 10 - X 8) -
    (X 0 * X 3 - X 1 * X 2) * (X 6 - X 4) * (X 9 - X 11)

theorem qp_eval_test (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) :
    MvPolynomial.eval ![x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] qp =
      (x1 - x3) * (x6 - x4) * (x8 * x11 - x9 * x10) -
        (x1 - x3) * (x4 * x7 - x5 * x6) * (x10 - x8) -
        (x2 - x0) * (x5 - x7) * (x8 * x11 - x9 * x10) +
        (x2 - x0) * (x4 * x7 - x5 * x6) * (x9 - x11) +
        (x0 * x3 - x1 * x2) * (x5 - x7) * (x10 - x8) -
        (x0 * x3 - x1 * x2) * (x6 - x4) * (x9 - x11) := by
  simp [qp]

theorem qp_ne_zero_test : qp ≠ 0 := by
  intro hz
  have h := congrArg (MvPolynomial.eval ![0,0,0,1,0,0,1,0,1,0,0,1]) hz
  simp [qp] at h

private lemma deg_linear12 (i j : Fin 12) :
    (X i - X j : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X])

private lemma deg_quad12 (i j k l : Fin 12) :
    (X i * X j - X k * X l : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 2 := by
  have hij : (X i * X j : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 2 := by
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hkl : (X k * X l : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 2 := by
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hij hkl)

private lemma deg_add4 {u v : MvPolynomial (Fin 12) ℝ}
    (hu : u.totalDegree ≤ 4) (hv : v.totalDegree ≤ 4) :
    (u + v).totalDegree ≤ 4 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le hu hv)

private lemma deg_sub4 {u v : MvPolynomial (Fin 12) ℝ}
    (hu : u.totalDegree ≤ 4) (hv : v.totalDegree ≤ 4) :
    (u - v).totalDegree ≤ 4 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le hu hv)

private lemma deg_term12 {A B C : MvPolynomial (Fin 12) ℝ}
    (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 1) (hC : C.totalDegree ≤ 2) :
    (A * B * C).totalDegree ≤ 4 := by
  have hAB : (A * B).totalDegree ≤ 2 := by
    have h := MvPolynomial.totalDegree_mul A B
    omega
  have h := MvPolynomial.totalDegree_mul (A * B) C
  omega


private lemma deg_term12_lql {A B C : MvPolynomial (Fin 12) ℝ}
    (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 2) (hC : C.totalDegree ≤ 1) :
    (A * B * C).totalDegree ≤ 4 := by
  have hAB : (A * B).totalDegree ≤ 3 := by
    have h := MvPolynomial.totalDegree_mul A B
    omega
  have h := MvPolynomial.totalDegree_mul (A * B) C
  omega

private lemma deg_term12_qll {A B C : MvPolynomial (Fin 12) ℝ}
    (hA : A.totalDegree ≤ 2) (hB : B.totalDegree ≤ 1) (hC : C.totalDegree ≤ 1) :
    (A * B * C).totalDegree ≤ 4 := by
  have hAB : (A * B).totalDegree ≤ 3 := by
    have h := MvPolynomial.totalDegree_mul A B
    omega
  have h := MvPolynomial.totalDegree_mul (A * B) C
  omega

theorem qp_degree_test2 : qp.totalDegree ≤ 4 := by
  unfold qp
  apply deg_sub4
  · apply deg_add4
    · apply deg_add4
      · apply deg_sub4
        · apply deg_sub4
          · apply deg_term12
            · exact deg_linear12 1 3
            · exact deg_linear12 6 4
            · exact deg_quad12 8 11 9 10
          · apply deg_term12_lql
            · exact deg_linear12 1 3
            · exact deg_quad12 4 7 5 6
            · exact deg_linear12 10 8
        · apply deg_term12
          · exact deg_linear12 2 0
          · exact deg_linear12 5 7
          · exact deg_quad12 8 11 9 10
      · apply deg_term12_lql
        · exact deg_linear12 2 0
        · exact deg_quad12 4 7 5 6
        · exact deg_linear12 9 11
    · apply deg_term12_qll
      · exact deg_quad12 0 3 1 2
      · exact deg_linear12 5 7
      · exact deg_linear12 10 8
  · apply deg_term12_qll
    · exact deg_quad12 0 3 1 2
    · exact deg_linear12 6 4
    · exact deg_linear12 9 11


private lemma line_eq_zero_of_mem {a b c : ℝ × ℝ} (h : c ∈ line[ℝ, a, b]) :
    (a.2 - b.2) * c.1 + (b.1 - a.1) * c.2 + (a.1 * b.2 - a.2 * b.1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨r, hr⟩ := h
  rw [← hr]
  simp [AffineMap.lineMap_apply_module, Prod.smul_def]
  ring

private lemma det3_zero_of_common_point {a1 b1 a2 b2 a3 b3 c : ℝ × ℝ}
    (h1 : c ∈ line[ℝ, a1, b1]) (h2 : c ∈ line[ℝ, a2, b2]) (h3 : c ∈ line[ℝ, a3, b3]) :
    (a1.2 - b1.2) * (b2.1 - a2.1) * (a3.1 * b3.2 - a3.2 * b3.1) -
      (a1.2 - b1.2) * (a2.1 * b2.2 - a2.2 * b2.1) * (b3.1 - a3.1) -
      (b1.1 - a1.1) * (a2.2 - b2.2) * (a3.1 * b3.2 - a3.2 * b3.1) +
      (b1.1 - a1.1) * (a2.1 * b2.2 - a2.2 * b2.1) * (a3.2 - b3.2) +
      (a1.1 * b1.2 - a1.2 * b1.1) * (a2.2 - b2.2) * (b3.1 - a3.1) -
      (a1.1 * b1.2 - a1.2 * b1.1) * (b2.1 - a2.1) * (a3.2 - b3.2) = 0 := by
  have e1 := line_eq_zero_of_mem h1
  have e2 := line_eq_zero_of_mem h2
  have e3 := line_eq_zero_of_mem h3
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![
    a1.2 - b1.2, b1.1 - a1.1, a1.1 * b1.2 - a1.2 * b1.1;
    a2.2 - b2.2, b2.1 - a2.1, a2.1 * b2.2 - a2.2 * b2.1;
    a3.2 - b3.2, b3.1 - a3.1, a3.1 * b3.2 - a3.2 * b3.1]
  have hvzero : M.mulVec ![c.1, c.2, 1] = 0 := by
    funext i
    fin_cases i <;> simp [M, Matrix.mulVec] <;> linarith
  have hvne : ![c.1, c.2, (1 : ℝ)] ≠ 0 := by
    intro hz
    have h := congrFun hz 2
    simp at h
  have hd : M.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨![c.1, c.2, 1], hvne, hvzero⟩
  rw [Matrix.det_fin_three] at hd
  simpa [M] using hd

private lemma qp_eval_zero_of_common {a1 b1 a2 b2 a3 b3 c : ℝ × ℝ}
    (h1 : c ∈ line[ℝ, a1, b1]) (h2 : c ∈ line[ℝ, a2, b2]) (h3 : c ∈ line[ℝ, a3, b3]) :
    MvPolynomial.eval ![a1.1,a1.2,b1.1,b1.2,a2.1,a2.2,b2.1,b2.2,a3.1,a3.2,b3.1,b3.2] qp = 0 := by
  rw [qp_eval_test]
  exact det3_zero_of_common_point h1 h2 h3

open OMA.R_Green69_green_69_R5

theorem OMA.solution : OMA.R_Green69_green_69_R5.H2 := by
  intro A₁ A₂ A₃ T hD12 hD13 hD23 hTsub hTcol huniqC huniqB huniqA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Q2G] using first_counting_inequality A₁ A₂ A₃ T hTsub huniqC huniqB huniqA
  · simpa [Q3G] using second_counting_inequality A₁ A₂ A₃ T hTsub huniqC huniqB huniqA
  · simpa [Q2G, W1G, sbbG] using third_counting_inequality A₁ A₂ A₃ T
  · simpa [W1G, sbbG, wG, S4G, EG] using W1G_sq_le A₁ A₂ A₃ T
  · refine ⟨qp, qp_ne_zero_test, qp_degree_test2, ?_⟩
    intro p hp
    have hpG : p ∈ Q3G A₁ A₂ A₃ T := by simpa [Q3G] using hp
    have hq := Finset.mem_filter.mp hpG
    rcases hq.2 with ⟨_ha12, _ha13, _ha23, _hb12, _hb13, _hb23, c, _hcA, ht1, ht2, ht3⟩
    have hl1 : c ∈ line[ℝ, p.1.1, p.1.2] := hTcol (p.1.1, p.1.2, c) ht1
    have hl2 : c ∈ line[ℝ, p.2.1.1, p.2.1.2] := hTcol (p.2.1.1, p.2.1.2, c) ht2
    have hl3 : c ∈ line[ℝ, p.2.2.1, p.2.2.2] := hTcol (p.2.2.1, p.2.2.2, c) ht3
    exact qp_eval_zero_of_common hl1 hl2 hl3

end
