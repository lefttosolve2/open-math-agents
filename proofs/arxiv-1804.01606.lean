import OMAStatements.S_arxiv_1804_01606

open Finset Filter Function OMA.S_arxiv_1804_01606
namespace Contain
variable {n : ℕ}
abbrev V (n : ℕ) := Finset (Fin n)
abbrev lo (F : Finset (V n)) (X : V n) := F.filter (fun Y => Y ⊂ X)
abbrev hi (F : Finset (V n)) (X : V n) := F.filter (fun Y => X ⊂ Y)
def rel (F : Finset (V n)) (X Y : V n) : Prop := ¬ X ⊆ Y ∧ ¬ Y ⊆ X ∧ X ∩ Y ∈ F ∧ X ∪ Y ∈ F
instance (F : Finset (V n)) (X Y : V n) : Decidable (rel F X Y) := by unfold rel; infer_instance
abbrev nb (F : Finset (V n)) (X : V n) := univ.filter (rel F X)
abbrev holes (F : Finset (V n)) := (F.biUnion (nb F)) \ F
abbrev G (F : Finset (V n)) := F ∪ holes F
lemma sym {F : Finset (V n)} {X Y : V n} : rel F X Y ↔ rel F Y X := by simp [rel, inter_comm X Y, union_comm X Y, and_left_comm]
lemma opposite {X D U : V n} (hd : D ⊆ X) (hu : X ⊆ U) : X ∩ (D ∪ (U \ X)) = D ∧ X ∪ (D ∪ (U \ X)) = U := by constructor <;> ext i <;> simp <;> grind
lemma nb_card (F : Finset (V n)) (X : V n) : (nb F X).card = (lo F X).card * (hi F X).card := by
  rw [← card_product]
  apply card_bij' (fun Y _ => (X ∩ Y, X ∪ Y)) (fun p _ => p.1 ∪ (p.2 \ X))
  · intro Y hY; obtain ⟨hx, hy, hm, hj⟩ := (mem_filter.mp hY).2
    simp only [mem_product, mem_filter]
    exact ⟨⟨hm, inter_subset_left, fun h => hx (h.trans inter_subset_right)⟩, hj, subset_union_left, fun h => hy (subset_union_right.trans h)⟩
  · intro p hp; obtain ⟨⟨hD,hDX⟩, hU,hXU⟩ := (by simpa only [mem_product, mem_filter] using hp : (_ ∧ _) ∧ _ ∧ _)
    obtain ⟨e,f⟩ := opposite hDX.1 hXU.1
    exact mem_filter.mpr ⟨mem_univ _, fun h => hDX.2 (e ▸ subset_inter Subset.rfl h), fun h => hXU.2 (f ▸ union_subset Subset.rfl h), e.symm ▸ hD, f.symm ▸ hU⟩
  · intro Y hY; ext i; simp; tauto
  · intro p hp; obtain ⟨⟨_,hDX⟩, _,hXU⟩ := (by simpa only [mem_product, mem_filter] using hp : (_ ∧ _) ∧ _ ∧ _)
    exact Prod.ext (opposite hDX.1 hXU.1).1 (opposite hDX.1 hXU.1).2
lemma totalFiber {α β : Type*} [DecidableEq β] (T : Finset α) (A : Finset β) (f : α → β) {s a : ℕ}
    (hm : ∀ Y ∈ T, f Y ∈ A) (hh : ∀ U ∈ A, (T.filter (fun Y => f Y = U)).card + s ≤ a) : T.card + s * A.card ≤ a * A.card := by
  simpa only [sum_add_distrib, ← card_eq_sum_card_fiberwise hm, sum_const, smul_eq_mul, mul_comm A.card] using sum_le_sum hh
lemma row {F : Finset (V n)} {a b : ℕ} (hf : forkFree (a+1) (b+1) F) (X : V n) :
    (F.filter (rel F X)).card + (lo F X).card * (hi F X).card ≤ a * (hi F X).card := by
  apply totalFiber _ _ (fun Y => X ∪ Y)
  · intro Y hY; obtain ⟨hx,hy,hd,hu⟩ := (mem_filter.mp hY).2; exact mem_filter.mpr ⟨hu, subset_union_left, fun h => hy (subset_union_right.trans h)⟩
  · intro U hU
    let R := (F.filter (rel F X)).filter (fun Y => X ∪ Y = U)
    obtain ⟨hu,hs⟩ := mem_filter.mp hU
    have sub : R ∪ lo F X ⊆ lo F U := by
      apply union_subset
      · intro Y hY; obtain ⟨h1,he⟩ := mem_filter.mp hY; obtain ⟨h1,h2⟩ := mem_filter.mp h1
        exact mem_filter.mpr ⟨h1, he ▸ subset_union_right, fun hh => h2.1 (hs.1.trans hh)⟩
      · intro Y hY; obtain ⟨h1,h2⟩ := mem_filter.mp hY; exact mem_filter.mpr ⟨h1, lt_trans h2 hs⟩
    have dis : Disjoint R (lo F X) := disjoint_left.mpr fun Y hr hy => (mem_filter.mp (mem_filter.mp hr).1).2.2.1 (mem_filter.mp hy).2.1
    have hh := card_le_card sub; rw [card_union_of_disjoint dis] at hh; exact hh.trans (Nat.le_of_lt_succ (hf U hu).1)
lemma col {F : Finset (V n)} {a b : ℕ} (hf : forkFree (a+1) (b+1) F) (X : V n) :
    (F.filter (rel F X)).card + (lo F X).card * (hi F X).card ≤ b * (lo F X).card := by
  rw [Nat.mul_comm (lo F X).card]; apply totalFiber _ _ (fun Y => X ∩ Y)
  · intro Y hY; obtain ⟨hx,hy,hd,hu⟩ := (mem_filter.mp hY).2; exact mem_filter.mpr ⟨hd, inter_subset_left, fun h => hx (h.trans inter_subset_right)⟩
  · intro D hD
    let R := (F.filter (rel F X)).filter (fun Y => X ∩ Y = D)
    obtain ⟨hd,hs⟩ := mem_filter.mp hD
    have sub : R ∪ hi F X ⊆ hi F D := by
      apply union_subset
      · intro Y hY; obtain ⟨h1,he⟩ := mem_filter.mp hY; obtain ⟨h1,h2⟩ := mem_filter.mp h1
        exact mem_filter.mpr ⟨h1, he ▸ inter_subset_right, fun hh => h2.2.1 (hh.trans hs.1)⟩
      · intro Y hY; obtain ⟨h1,h2⟩ := mem_filter.mp hY; exact mem_filter.mpr ⟨h1, lt_trans hs h2⟩
    have dis : Disjoint R (hi F X) := disjoint_left.mpr fun Y hr hy => (mem_filter.mp (mem_filter.mp hr).1).2.1 (mem_filter.mp hy).2.1
    have hh := card_le_card sub; rw [card_union_of_disjoint dis] at hh; exact hh.trans (Nat.le_of_lt_succ (hf D hd).2)
lemma numeric {a b d u z : ℕ} (hd : d ≤ a) (hu : u ≤ b) (hz₁ : 2*d*u ≤ z+a*u) (hz₂ : 2*d*u ≤ z+b*d) : a*u+b*d ≤ a*b+2*z := by
  zify at *
  by_cases h : 2*(d:ℤ) ≤ a
  · nlinarith [mul_nonneg (show 0 ≤ (a:ℤ)-2*d by omega) (show 0 ≤ (b:ℤ)-u by omega)]
  · by_cases h' : 2*(u:ℤ) ≤ b
    · nlinarith [mul_nonneg (show 0 ≤ (a:ℤ)-d by omega) (show 0 ≤ (b:ℤ)-2*u by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ 2*(u:ℤ)-b by omega) (show 0 ≤ 2*(d:ℤ)-a by omega)]
lemma sum_edges (F : Finset (V n)) : containmentPairCount F = ∑ X ∈ F, (hi F X).card := by
  unfold containmentPairCount; simp only [card_filter]; exact sum_product F F _
lemma sum_edges' (F : Finset (V n)) : containmentPairCount F = ∑ X ∈ F, (lo F X).card := by rw [sum_edges]; simp only [card_filter]; rw [sum_comm]
lemma totalEdges (F : Finset (V n)) (a b : ℕ) (hf : forkFree (a+1) (b+1) F) : (a+b)*containmentPairCount F ≤ a*b*(G F).card := by
  let H := holes F
  have splitting (X) (hx : X ∈ F) : (H.filter (rel F X)).card + (F.filter (rel F X)).card = (nb F X).card := by
    have h : (H.filter (rel F X)) ∪ (F.filter (rel F X)) = nb F X := by
      ext Y; simp only [mem_union, mem_filter, mem_univ, true_and]; constructor
      · tauto
      · intro hr; by_cases hy : Y ∈ F
        · exact Or.inr ⟨hy,hr⟩
        · exact Or.inl ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨X,hx,mem_filter.mpr ⟨mem_univ _,hr⟩⟩,hy⟩,hr⟩
    have dj : Disjoint (H.filter (rel F X)) (F.filter (rel F X)) := disjoint_left.mpr fun Y hy hz => (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hz).1
    rw [← card_union_of_disjoint dj,h]
  have loc (X) (hx : X ∈ F) : a*(hi F X).card+b*(lo F X).card ≤ a*b+2*(H.filter (rel F X)).card := by
    have hh := splitting X hx; rw [nb_card] at hh
    have ⟨hl,hu⟩ := hf X hx
    apply numeric (Nat.le_of_lt_succ hl) (Nat.le_of_lt_succ hu) <;> nlinarith only [hh, row hf X, col hf X]
  have atHole (Y) (hy : Y ∈ H) : 2 * (F.filter (rel F Y)).card ≤ a*b := by
    obtain ⟨X,hx,hr⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    obtain ⟨hn,hn',hm,hj⟩ := (mem_filter.mp hr).2
    have hL : lo F Y ⊆ lo F (X ∪ Y) := fun Z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_of_lt_of_le (mem_filter.mp hz).2 subset_union_right⟩
    have hU : hi F Y ⊆ hi F (X ∩ Y) := fun Z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_of_le_of_lt inter_subset_right (mem_filter.mp hz).2⟩
    have hd := (card_le_card hL).trans (Nat.le_of_lt_succ (hf _ hj).1)
    have hu := (card_le_card hU).trans (Nat.le_of_lt_succ (hf _ hm).2)
    have h1 := row hf Y; have h2 := col hf Y; zify at hd hu h1 h2 ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu), (Nat.cast_nonneg ((lo F Y).card * (hi F Y).card) : (0:ℤ) ≤ _)]
  have sw : (∑ X ∈ F, (H.filter (rel F X)).card) = ∑ Y ∈ H, (F.filter (rel F Y)).card := by
    simp only [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun Y _ => sum_congr rfl fun X _ => by by_cases hr : rel F X Y <;> simp_all [sym (X := Y) (Y := X)]
  have hh := sum_le_sum loc; simp only [sum_add_distrib, ← mul_sum, ← sum_edges, ← sum_edges', sw, sum_const, smul_eq_mul] at hh
  have hh' := sum_le_sum atHole; simp only [← mul_sum, sum_const, smul_eq_mul] at hh'
  have dj : Disjoint F H := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  change _ ≤ a*b*(F ∪ H).card
  rw [card_union_of_disjoint dj]; nlinarith only [hh,hh']
abbrev anc (F : Finset (V n)) (X : V n) := F.filter (fun Y => Y ⊆ X)
abbrev des (F : Finset (V n)) (X : V n) := F.filter (fun Y => X ⊆ Y)
lemma wit {F : Finset (V n)} {Z} (hz : Z ∈ G F) : ∃ D ∈ F, ∃ P ∈ des F D, ∃ U ∈ des F D, D ⊆ Z ∧ Z ⊆ U ∧ Z = D ∪ (U \ P) := by
  rcases mem_union.mp hz with hm | hr
  · exact ⟨Z,hm,Z,by simp [hm],Z,by simp [hm],Subset.rfl,Subset.rfl,by simp⟩
  obtain ⟨P,hP,hr⟩ := mem_biUnion.mp (mem_sdiff.mp hr).1; obtain ⟨_,_,hd,hu⟩ := (mem_filter.mp hr).2
  refine ⟨P ∩ Z,hd,P,mem_filter.mpr ⟨hP,inter_subset_left⟩,P ∪ Z,mem_filter.mpr ⟨hu,inter_subset_left.trans subset_union_left⟩,inter_subset_right,subset_union_right,?_⟩
  ext i; simp; tauto
lemma degree {F : Finset (V n)} {a b : ℕ} (hf : forkFree (a+1) (b+1) F) {Q : V n} (hq : Q ∈ G F) : (lo (G F) Q).card ≤ (a+1)*((b+1)*(b+1)) := by
  have ancB (U) (hu : U ∈ F) : (anc F U).card ≤ a+1 := by
    have sub : anc F U ⊆ insert U (lo F U) := by intro Y hy; simp_all [Finset.ssubset_iff_subset_ne]; grind
    exact ((card_le_card sub).trans (card_insert_le _ _)).trans (Nat.add_le_add_right (Nat.le_of_lt_succ (hf U hu).1) _)
  have desB (D) (hd : D ∈ F) : (des F D).card ≤ b+1 := by
    have sub : des F D ⊆ insert D (hi F D) := by intro Y hy; simp_all [Finset.ssubset_iff_subset_ne]; grind
    exact ((card_le_card sub).trans (card_insert_le _ _)).trans (Nat.add_le_add_right (Nat.le_of_lt_succ (hf D hd).2) _)
  obtain ⟨_,_,_,_,U,hU,_,hQU,_⟩ := wit hq
  let T (D : V n) := ((des F D) ×ˢ (des F D)).image (fun p => D ∪ (p.2 \ p.1))
  have sub : lo (G F) Q ⊆ (anc F U).biUnion T := by
    intro Y hy; obtain ⟨hY,hYQ⟩ := mem_filter.mp hy; obtain ⟨D,hd,P,hP,U',hu,hDY,_,he⟩ := wit hY
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,hDY.trans (hYQ.1.trans hQU)⟩,mem_image.mpr ⟨(P,U'),mem_product.mpr ⟨hP,hu⟩,he.symm⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ anc F U, (b+1)*(b+1) := by
      apply sum_le_sum; intro D hD; refine card_image_le.trans ?_; rw [card_product]; exact Nat.mul_le_mul (desB D (mem_filter.mp hD).1) (desB D (mem_filter.mp hD).1)
    _ ≤ _ := by simp only [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (ancB U (mem_filter.mp hU).1)

def L (K : Type*) [Field K] (F : Finset (V n)) (X : V n) : K := ∑ Y ∈ F, if Y ⊆ X then ((X.card.choose Y.card : K)⁻¹) else 0
lemma term (X Y : V n) (hne : Y ≠ X) :
    (∑ i ∈ X, if Y ⊆ X.erase i then (((X.erase i).card.choose Y.card : ℝ)⁻¹) else 0) = X.card * (if Y ⊆ X then ((X.card.choose Y.card : ℝ)⁻¹) else 0) := by
  by_cases h : Y ⊆ X
  · have ht := card_lt_card (show Y ⊂ X from lt_of_le_of_ne h hne)
    have he : ∀ i ∈ X, (if Y ⊆ X.erase i then (((X.erase i).card.choose Y.card : ℝ)⁻¹) else 0) = (if i ∉ Y then (((X.card-1).choose Y.card : ℝ)⁻¹) else 0) := by intro i hi; simp [subset_erase, h, card_erase_of_mem hi]
    rw [sum_congr rfl he, if_pos h, ← sum_filter]; simp only [sum_const, nsmul_eq_mul]; rw [← sdiff_eq_filter, card_sdiff_of_subset h]
    have hn := Nat.choose_mul_succ_eq (X.card-1) Y.card; rw [show X.card-1+1 = X.card by omega] at hn
    have ha := Nat.choose_pos (show Y.card ≤ X.card-1 by omega); have hb := Nat.choose_pos ht.le
    have h' : (↑((X.card-1).choose Y.card) : ℝ) * X.card = ↑(X.card.choose Y.card) * ↑(X.card - Y.card) := by exact_mod_cast hn
    field_simp; linarith
  · rw [if_neg h, mul_zero]; exact sum_eq_zero fun i hi => if_neg fun hy => h (hy.trans (erase_subset _ _))
lemma maximum (F : Finset (V n)) (r : ℝ) (hr : 0 ≤ r) (hh : ∀ X ∈ F, L ℝ F X ≤ r) (X : V n) : L ℝ F X ≤ r := by
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases hx : X ∈ F
    · exact hh X hx
    by_cases he : X = ∅
    · subst X; simpa [L, hx, sum_ite_eq'] using hr
    have recur : (∑ i ∈ X, L ℝ F (X.erase i)) = X.card * L ℝ F X := by unfold L; rw [sum_comm, mul_sum]; exact sum_congr rfl fun Y hy => term X Y (ne_of_mem_of_not_mem hy hx)
    have hs := sum_le_sum (fun i hi => ih (X.erase i) (erase_ssubset hi)); rw [recur] at hs; simp only [sum_const, nsmul_eq_mul] at hs
    exact le_of_mul_le_mul_left hs (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he))
lemma inner_choose {m j : ℕ} (hj : 0 < j) (hm : j < m) : m ≤ m.choose j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    by_cases h : j=m
    · subst j; simp
    by_cases h' : j=1
    · subst j; simp
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have h1 := ih (j := t) (by omega) (by omega); have h2 := Nat.choose_pos (show t.succ ≤ m by omega); rw [Nat.choose_succ_succ]; omega
lemma locL (F : Finset (V n)) (m c : ℕ) (hm : 0 < m) (hs : ∀ Y ∈ F, m ≤ Y.card) (hf : ∀ X ∈ F, (lo F X).card ≤ c) {X : V n} (hx : X ∈ F) : L ℝ F X ≤ 1 + c / (m:ℝ) := by
  let D := lo F X
  have eq : L ℝ F X = 1 + ∑ Y ∈ D, ((X.card.choose Y.card : ℝ)⁻¹) := by
    rw [L, ← sum_filter]; have he : F.filter (fun Y => Y ⊆ X) = insert X D := by ext Y; simp [D, Finset.ssubset_iff_subset_ne]; grind
    rw [he, sum_insert (by simp [D]), Nat.choose_self]; simp
  rw [eq,add_le_add_iff_left]
  calc
    _ ≤ ∑ _ ∈ D, (m:ℝ)⁻¹ := by
      apply sum_le_sum; intro Y hy; obtain ⟨hy,hYX⟩ := mem_filter.mp hy; apply inv_anti₀ (by positivity)
      exact_mod_cast (hs X hx).trans (inner_choose (hm.trans_le (hs Y hy)) (card_lt_card hYX))
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ c by exact_mod_cast hf X hx) (show 0 ≤ (m:ℝ)⁻¹ by positivity)
lemma mono_low {n m j : ℕ} (hj : j ≤ m) (hm : 2*m ≤ n) : n.choose j ≤ n.choose m := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; rfl
  | succ m ih => rcases hj.lt_or_eq with h|rfl; exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega)); rfl
lemma trim (F : Finset (V n)) (m : ℕ) (hn : 2*m ≤ n) : (F.filter (fun Y => Y.card < m)).card ≤ m * n.choose m := by
  let S := F.filter (fun Y => Y.card < m)
  have sub : S ⊆ (range m).biUnion (fun j => (univ : V n).powersetCard j) := by intro Y hy; exact mem_biUnion.mpr ⟨Y.card,mem_range.mpr (mem_filter.mp hy).2,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ range m, n.choose m := by apply sum_le_sum; intro j hj; simpa using mono_low (mem_range.mp hj).le hn
    _ = _ := by simp
lemma low_ratio (m : ℕ) : Tendsto (fun n : ℕ => (m:ℝ)*n.choose m / (n.choose (n/2):ℝ)) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (m+1)] with n hn
    have hc := Nat.choose_succ_right_eq n m; have h1 := Nat.choose_le_middle (m+1) n; have h2 := Nat.choose_pos (show n/2 ≤ n by omega)
    have h3 : (0:ℝ) < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m < n by omega))
    refine (show (m:ℝ)*n.choose m / (n.choose (n/2):ℝ) ≤ ((m:ℝ)*(m+1))/((n:ℝ)-m) from ?_)
    apply (div_le_div_iff₀ (by positivity) h3).mpr
    have hh : (n.choose (m+1):ℝ)*(m+1) = (n.choose m:ℝ)*((n:ℝ)-m) := by zify [show m ≤ n by omega] at hc; exact_mod_cast hc
    have hle : (n.choose (m+1):ℝ) ≤ n.choose (n/2) := by exact_mod_cast h1
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (m:ℝ)*(m+1) by positivity), congrArg (fun x : ℝ => (m:ℝ)*x) hh]
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)+ -m) atTop atTop)
lemma highbound (m c : ℕ) (hm : 0 < m) (F : Finset (V n)) (hf : ∀ X ∈ F, (lo F X).card ≤ c) : ((F.filter (fun Y => m ≤ Y.card)).card : ℝ) / n.choose (n/2) ≤ 1 + c / (m:ℝ) := by
  let J := F.filter (fun Y => m ≤ Y.card)
  have hs (X) (hx : X ∈ J) := locL J m c hm (fun _ hy => (mem_filter.mp hy).2) (fun X hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hf X (mem_filter.mp hx).1)) hx
  have hh := maximum J _ (by positivity) hs univ; refine le_trans ?_ hh; simp only [L, subset_univ, if_true, card_univ, Fintype.card_fin]
  calc
    _ = ∑ _ ∈ J, (n.choose (n/2):ℝ)⁻¹ := by simp [J, div_eq_mul_inv]
    _ ≤ _ := by apply sum_le_sum; intro Y _; apply inv_anti₀; exact_mod_cast Nat.choose_pos (by simpa using Y.card_le_univ : Y.card ≤ n); exact_mod_cast Nat.choose_le_middle Y.card n
lemma eventual_bound (c : ℕ) {r : ℝ} (hr : 1 < r) : ∀ᶠ n : ℕ in atTop, ∀ F : Finset (V n), (∀ X ∈ F, (lo F X).card ≤ c) → (F.card : ℝ) / n.choose (n/2) < r := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((c:ℝ)/(r-1)+1); have hpos : 0 < r-1 := by linarith
  have hm' : (0:ℝ) < m := by linarith [div_nonneg (Nat.cast_nonneg c) hpos.le]
  have hh : c / (m:ℝ) < r-1 := by apply (div_lt_iff₀ hm').mpr; linarith [(div_lt_iff₀ hpos).mp (show (c:ℝ)/(r-1) < m by linarith)]
  filter_upwards [(low_ratio m).eventually_lt_const (show 0 < r-1-c/(m:ℝ) by linarith),eventually_ge_atTop (2*m)] with n hn hm2 F hf
  have h1 := highbound m c (by exact_mod_cast hm') F hf; have h2 := trim F m hm2
  have hh' : ((F.filter (fun Y => Y.card < m)).card : ℝ) / n.choose (n/2) ≤ (m:ℝ)*n.choose m / n.choose (n/2) := by gcongr; exact_mod_cast h2
  have he : (F.filter (fun Y => m ≤ Y.card)).card + (F.filter (fun Y => Y.card < m)).card = F.card := by simpa using F.card_filter_add_card_filter_not (fun Y => m ≤ Y.card)
  rw [← he, Nat.cast_add, add_div]; linarith
lemma upper (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (v : ℝ) (hv : (a:ℝ)*b/(a+b) < v) : ∀ᶠ n : ℕ in atTop, (maxContainmentPairs n (a+1) (b+1) : ℝ)/n.choose (n/2) < v := by
  classical
  let w : ℝ := (a:ℝ)*b/(a+b); have hw : 0 < w := by dsimp [w]; positivity
  filter_upwards [eventual_bound ((a+1)*((b+1)*(b+1))) ((one_lt_div hw).mpr hv)] with n hn
  let S := (univ : Finset (Finset (V n))).filter (forkFree (a+1) (b+1))
  have hS : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [forkFree]⟩⟩
  obtain ⟨F,hF,hmax⟩ := exists_mem_eq_sup S hS containmentPairCount; have he : maxContainmentPairs n (a+1) (b+1) = containmentPairCount F := hmax
  have hf := (mem_filter.mp hF).2; have he' := totalEdges F a b hf; have hs := (lt_div_iff₀ hw).mp (hn (G F) (fun X hx => degree hf hx))
  have hC := Nat.choose_pos (show n/2 ≤ n by omega)
  have hR : ((a:ℝ)+b)*containmentPairCount F ≤ (a:ℝ)*b*(G F).card := by exact_mod_cast he'
  rw [he]; refine lt_of_le_of_lt ?_ hs; dsimp [w]; field_simp; nlinarith

abbrev Vec (t m : ℕ) := Fin t → V m
variable {t m N r : ℕ}
def nk (r s : ℕ) := if s ≤ r then s else s-1
lemma nk_mono (r : ℕ) : Monotone (nk r) := by intro x y h; simp [nk]; split_ifs <;> omega
lemma nk_eq {r s t : ℕ} (he : nk r s = nk r t) : s=t ∨ (s=r ∨ s=r+1) ∧ (t=r ∨ t=r+1) := by unfold nk at he; split_ifs at he <;> omega
lemma nk_act (r s : ℕ) : nk r s = r ↔ s = r ∨ s = r+1 := by unfold nk; split_ifs <;> omega
abbrev kv (r : ℕ) (p : Vec t m) := fun i => nk r (p i).card
abbrev act (r : ℕ) (p : Vec t m) := ∃ i, kv r p i = r
abbrev T (r : ℕ) (key : Vec t m → ℕ) (N : ℕ) := (univ : Finset (Vec t m × V N)).filter (fun x => act r x.1 ∧ x.2.card+key x.1=N/2)
abbrev active (t m r : ℕ) := (univ : Finset (Vec t m)).filter (act r)
abbrev bad (m r : ℕ) := (univ : Finset (V m)).filter (fun x => nk r x.card ≠ r)
def C (n : ℕ) := n.choose (n/2)
lemma cent_pos (n : ℕ) : 0 < C n := Nat.choose_pos (by omega)
lemma cent_add (n d : ℕ) : C (n+d) ≤ 2^d * C n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step (p : ℕ) : C (p+1) ≤ 2*C p := by
      rcases he : (p+1)/2 with _|t
      · simp [C,he]; have := cent_pos p; unfold C at this; omega
      · simp only [C,he,Nat.choose_succ_succ]; have := Nat.choose_le_middle t p; have := Nat.choose_le_middle t.succ p; omega
    rw [pow_succ]; calc
      _ ≤ 2*C (n+d) := step _
      _ ≤ _ := by nlinarith
lemma offset (j : ℕ) : Tendsto (fun n => (n.choose (n/2-j):ℝ) / C n) atTop (nhds 1) := by
  induction j with
  | zero =>
    apply tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_); simp only [Nat.sub_zero]; change 1 = (C n : ℝ) / C n; exact (div_self (by exact_mod_cast (cent_pos n).ne')).symm
  | succ j ih =>
    let s (n : ℕ) : ℝ := ((n/2-j:ℕ):ℝ); let t (n : ℕ) : ℝ := ((n-(n/2-j)+1:ℕ):ℝ); let ratio (n : ℕ) : ℝ := s n / t n
    have hr : Tendsto ratio atTop (nhds 1) := by
      have htdNat : Tendsto (fun n : ℕ => n-(n/2-j)+1) atTop atTop := tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun n hn => by omega
      have htd : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.comp htdNat
      have hzero := (tendsto_const_nhds (x := ((2*j+2:ℕ):ℝ))).div_atTop htd
      have he : Tendsto (fun n => 1-ratio n) atTop (nhds 0) := by
        apply squeeze_zero' _ _ hzero
        · filter_upwards with n
          have ht : 0 < t n := by dsimp [t]; positivity
          have hs : s n ≤ t n := by dsimp only [s,t]; exact_mod_cast (show n/2-j ≤ n-(n/2-j)+1 by omega)
          change 0 ≤ 1-s n/t n; rw [sub_nonneg,div_le_one ht]; exact hs
        · filter_upwards with n
          have ht : 0 < t n := by dsimp [t]; positivity
          change 1-s n/t n ≤ _/t n; rw [sub_div' ht.ne',div_le_div_iff_of_pos_right ht]
          have h : t n ≤ s n + ((2*j+2:ℕ):ℝ) := by dsimp only [s,t]; exact_mod_cast (show n-(n/2-j)+1 ≤ (n/2-j)+(2*j+2) by omega)
          linarith
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
    apply (show Tendsto (fun n => ((n.choose (n/2-j):ℝ)/C n)*ratio n) atTop (nhds 1) by simpa using ih.mul hr).congr'
    filter_upwards [eventually_ge_atTop (2*(j+1))] with n hn
    let k := n/2-(j+1); have hk : k+1 = n/2-j := by dsimp [k]; omega
    have hh := Nat.choose_succ_right_eq n k; have hc : (C n : ℝ) ≠ 0 := by exact_mod_cast (cent_pos n).ne'
    have h2 : (t n) ≠ 0 := by dsimp [t]; positivity
    rw [show n-k = n-(n/2-j)+1 by dsimp [k]; omega,hk] at hh
    change ((n.choose (n/2-j):ℝ)/C n)*(s n/t n) = (n.choose k:ℝ)/ C n; field_simp
    have he : (n.choose (n/2-j):ℝ)*s n = (n.choose k:ℝ)*t n := by dsimp only [s,t]; exact_mod_cast hh
    nlinarith [congrArg (fun x : ℝ => (C n:ℝ)*x) he]
lemma card_good : (active t m r).card + (bad m r).card^t = (2^m)^t := by
  have he : ((univ : Finset (Vec t m)).filter (fun p => ¬ act r p)) = Fintype.piFinset (fun _ : Fin t => bad m r) := by ext x; simp [act, kv, bad]
  have h := (univ : Finset (Vec t m)).card_filter_add_card_filter_not (act r); rw [he] at h; simpa [Vec,V,Fintype.card_piFinset] using h
lemma bad_lt (hr : r ≤ m) : (bad m r).card < 2^m := by
  have hn : ((univ : V m).powersetCard r).Nonempty := powersetCard_nonempty.mpr (by simpa using hr)
  obtain ⟨X,hX⟩ := hn; have hm := (mem_powersetCard.mp hX).2
  have hlt : bad m r ⊂ univ := ⟨subset_univ _,fun he => (mem_filter.mp (he (mem_univ X))).2 (by simp [hm,nk])⟩
  simpa [V] using card_lt_card hlt
lemma active_density (m r : ℕ) (hr : r ≤ m) : Tendsto (fun t : ℕ => ((active t m r).card : ℝ)/(2:ℝ)^(t*m)) atTop (nhds 1) := by
  let z : ℝ := (bad m r).card/(2:ℝ)^m
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast bad_lt hr)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hz hz'); simp only [sub_zero] at hh
  apply hh.congr' (Eventually.of_forall fun t => ?_); change 1-z^t = _
  have he : ((active t m r).card:ℝ) + ((bad m r).card:ℝ)^t = ((2:ℝ)^m)^t := by exact_mod_cast card_good
  dsimp only [z]; rw [div_pow,Nat.mul_comm t, pow_mul]; field_simp; linarith
lemma countT (key : Vec t m → ℕ) (hN : ∀ p, key p ≤ N/2) : (T r key N).card = ∑ p ∈ active t m r, N.choose (N/2-key p) := by
  have hs := card_eq_sum_card_fiberwise (s := T r key N) (t := active t m r) (f := Prod.fst) (fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩)
  rw [hs]; apply sum_congr rfl; intro p hp
  have he : (T r key N).filter (fun x => x.1=p) = {p} ×ˢ (univ : V N).powersetCard (N/2-key p) := by
    ext ⟨v,w⟩; simp only [mem_filter,mem_product,mem_singleton,mem_univ,true_and,mem_powersetCard,subset_univ]
    have h := (mem_filter.mp hp).2; have := hN p
    by_cases e : v=p
    · subst v; simp [h]; omega
    · simp [e]
  rw [he,card_product,card_singleton,one_mul,card_powersetCard,card_univ,Fintype.card_fin]
lemma densityT (key : Vec t m → ℕ) : Tendsto (fun n => ((T r key n).card : ℝ)/C n) atTop (nhds (active t m r).card) := by
  have h := tendsto_finsetSum (active t m r) (fun p _ => offset (key p)); simp at h; apply h.congr'
  filter_upwards [eventually_ge_atTop (2*univ.sup key)] with n hn
  rw [countT key (fun p => by have := le_sup (s:=univ) (f:=key) (mem_univ p); omega),Nat.cast_sum,sum_div]
lemma pivot (r : ℕ) (ht : 0 < t) : ∃ J : (Fin t → ℕ) → Fin t, ∀ s : Fin t → ℕ, (∃ i, s i = r) → s (J s) = r := by
  classical
  exact ⟨fun s => if h : ∃ i, s i = r then h.choose else ⟨0,ht⟩,fun s h => by simpa [h] using h.choose_spec⟩
lemma makeKey (r m : ℕ) (J : (Fin t → ℕ) → Fin t) : ∃ key : Vec t m → ℕ, Monotone key ∧ ∀ p q, p ≤ q → (key p = key q ↔ kv r p = kv r q ∧ ∀ i, i ≠ J (kv r p) → p i = q i) := by
  classical
  let s (p : Vec t m) := ∑ i, kv r p i; let u (p : Vec t m) := ∑ i ∈ univ.erase (J (kv r p)), (p i).card; let K := t*m+1
  have hu (p : Vec t m) : u p < K := by
    have hh : u p ≤ ∑ i ∈ (univ : Finset (Fin t)), m := (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; omega)).trans (sum_le_sum fun i _ => by simpa using (p i).card_le_univ)
    simpa [K] using Nat.lt_succ_of_le hh
  have hs {p q : Vec t m} (h : p ≤ q) : s p ≤ s q := sum_le_sum fun i _ => nk_mono r (card_le_card (h i))
  have hs' {p q : Vec t m} (h : p ≤ q) (he : s p = s q) : kv r p = kv r q := by funext i; exact (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => nk_mono r (card_le_card (h j)))).mp he i (mem_univ _)
  have monoU {p q : Vec t m} (h : p ≤ q) (he : kv r p = kv r q) : u p ≤ u q := by simp only [u,he]; exact sum_le_sum fun i _ => card_le_card (h i)
  refine ⟨fun p => K*s p+u p,?_,?_⟩
  · intro p q h; change K*s p+u p ≤ K*s q+u q; rcases (hs h).lt_or_eq with h'|h'
    · have h1 := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h'); nlinarith only [h1,hu p,Nat.zero_le (u q)]
    · rw [h']; exact Nat.add_le_add_left (monoU h (hs' h h')) _
  · intro p q h; constructor
    · intro he; change K*s p+u p = K*s q+u q at he
      have eqS : s p = s q := by by_contra hne; have h1 := Nat.mul_le_mul_left K (lt_of_le_of_ne (hs h) hne); nlinarith only [h1,he,hu p,Nat.zero_le (u q)]
      have eqV := hs' h eqS; refine ⟨eqV,fun i hi => eq_of_subset_of_card_le (h i) (le_of_eq (Eq.symm ?_))⟩
      rw [eqS] at he; have eqU : u p = u q := by omega
      simp only [u,eqV] at eqU
      apply (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ.erase (J (kv r q))) => card_le_card (h j))).mp eqU; simpa [←eqV] using hi
    · rintro ⟨eqV,ho⟩; have eqS : s p = s q := by simp [s,eqV]
      simp only [eqS,Nat.add_right_inj,u,←eqV]; exact sum_congr rfl fun i hi => congrArg card (ho i (mem_erase.mp hi).1)
lemma fiber [DecidableLT (Vec t m × V N)] {J : (Fin t → ℕ) → Fin t} {key : Vec t m → ℕ} (hJ : ∀ s : Fin t → ℕ, (∃ i, s i=r) → s (J s)=r)
    (mon : Monotone key) (hK : ∀ p q, p ≤ q → (key p=key q ↔ kv r p=kv r q ∧ ∀ i, i ≠ J (kv r p) → p i=q i)) (x : Vec t m × V N) (hx : x ∈ T r key N) :
    let X := x.1 (J (kv r x.1))
    ((T r key N).filter (fun y => y < x)).card = (univ.filter (fun z : V m => z < X ∧ nk r z.card=nk r X.card)).card ∧
    ((T r key N).filter (fun y => x < y)).card = (univ.filter (fun z : V m => X < z ∧ nk r z.card=nk r X.card)).card := by
  classical
  let i := J (kv r x.1); let X := x.1 i; let f (z : V m) : Vec t m × V N := (update x.1 i z,x.2)
  have emb {u v} : f u ≤ f v ↔ u ≤ v := by
    constructor
    · intro h; have hh := h.1 i; simpa [f] using hh
    · intro h; refine ⟨fun j => ?_, le_rfl⟩; by_cases e : j=i <;> simp [f,update,e,h]
  let E := OrderEmbedding.ofMapLEIff f (fun _ _ => emb)
  have eX : E X = x := by change (update x.1 i (x.1 i),x.2) = x; simp
  have compr {p q : Vec t m × V N} (hp : p ∈ T r key N) (hq : q ∈ T r key N) (h : p ≤ q) : kv r p.1 = kv r q.1 ∧ (∀ j, j ≠ J (kv r p.1) → p.1 j = q.1 j) ∧ p.2=q.2 := by
    have h1 := (mem_filter.mp hp).2.2; have h2 := (mem_filter.mp hq).2.2; have h3 := mon h.1; have h4 := card_le_card h.2
    obtain ⟨hh1,hh2⟩ := (hK _ _ h.1).mp (by omega); exact ⟨hh1,hh2,eq_of_subset_of_card_le h.2 (by omega)⟩
  have sur {y} (hy : y ∈ T r key N) (h : y ≤ x ∨ x ≤ y) : ∃ z, E z=y ∧ nk r z.card=nk r X.card := by
    have hh : kv r y.1=kv r x.1 ∧ (∀ j, j ≠ i → y.1 j=x.1 j) ∧ y.2=x.2 := by
      rcases h with h|h
      · obtain ⟨he,hs,ht⟩ := compr hy hx h; exact ⟨he,by simpa [i,he] using hs,ht⟩
      · obtain ⟨he,hs,ht⟩ := compr hx hy h; exact ⟨he.symm,fun j hj => (hs j hj).symm,ht.symm⟩
    refine ⟨y.1 i,Prod.ext ?_ hh.2.2.symm,congrFun hh.1 i⟩; change update x.1 i (y.1 i) = y.1
    funext j; by_cases hji : j=i <;> simp [update,hji,hh.2.1]
  have inc {z : V m} (hz : nk r z.card = nk r X.card) (h : z ≤ X ∨ X ≤ z) : E z ∈ T r key N := by
    have he : kv r (f z).1=kv r x.1 := by
      funext j; by_cases e : j=i
      · subst j; simpa [kv,f,X] using hz
      · simp [f,kv,update,e]
    have ho : ∀ j, j ≠ i → (f z).1 j = x.1 j := fun j hj => by simp [f,update,hj]
    have he' : key (f z).1 = key x.1 := by
      rcases h with h|h
      · have hl := (emb.mpr h).1; change (f z).1 ≤ (E X).1 at hl; rw [eX] at hl; exact (hK _ _ hl).mpr ⟨he,by simpa [he,i] using ho⟩
      · have hl := (emb.mpr h).1; change (E X).1 ≤ (f z).1 at hl; rw [eX] at hl; exact ((hK _ _ hl).mpr ⟨he.symm,fun j hj => (ho j hj).symm⟩).symm
    have hm := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,⟨i,(congrFun he i).trans (hJ _ hm.1)⟩,by change x.2.card+key (f z).1=N/2; simpa [he'] using hm.2⟩
  constructor
  all_goals
    conv_rhs => rw [← card_map E.toEmbedding]
    apply congrArg card; ext y; simp only [mem_filter,mem_univ,true_and,Finset.mem_map]
  · constructor
    · rintro ⟨hy,h⟩; obtain ⟨z,rfl,hz⟩ := sur (mem_filter.mpr ⟨mem_univ _,hy⟩) (Or.inl h.le); rw [←eX] at h; exact ⟨z,⟨E.lt_iff_lt.mp h,hz⟩,rfl⟩
    · rintro ⟨z,⟨h,hz⟩,rfl⟩; exact ⟨(mem_filter.mp (inc hz (Or.inl h.le))).2,eX ▸ E.strictMono h⟩
  · constructor
    · rintro ⟨hy,h⟩; obtain ⟨z,rfl,hz⟩ := sur (mem_filter.mpr ⟨mem_univ _,hy⟩) (Or.inr h.le); rw [←eX] at h; exact ⟨z,⟨E.lt_iff_lt.mp h,hz⟩,rfl⟩
    · rintro ⟨z,⟨h,hz⟩,rfl⟩; exact ⟨(mem_filter.mp (inc hz (Or.inr h.le))).2,eX ▸ E.strictMono h⟩
lemma dn (X : V m) (hx : X.card = r+1) : (univ.filter (fun Y : V m => Y ⊂ X ∧ nk r Y.card = nk r X.card)).card = r+1 := by
  have he : univ.filter (fun Y : V m => Y ⊂ X ∧ nk r Y.card = nk r X.card) = X.powersetCard r := by
    ext Y; simp only [mem_filter, mem_univ, true_and, mem_powersetCard]; constructor
    · rintro ⟨h,hk⟩; exact ⟨h.1, by have := nk_eq hk; have := card_lt_card h; omega⟩
    · rintro ⟨h,hr⟩; exact ⟨lt_of_le_of_ne h (by rintro rfl; omega), by simp [hr,hx,nk]⟩
  rw [he,card_powersetCard,hx,Nat.choose_succ_self_right]
lemma up (X : V m) (hx : X.card = r) : (univ.filter (fun Y : V m => X ⊂ Y ∧ nk r Y.card = nk r X.card)).card = m-r := by
  have he : univ.filter (fun Y : V m => X ⊂ Y ∧ nk r Y.card = nk r X.card) = ((univ : V m).powersetCard (r+1)).filter (fun Y => X ⊆ Y) := by
    ext Y; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]; constructor
    · rintro ⟨h,hk⟩; exact ⟨by have := nk_eq hk; have := card_lt_card h; omega,h.1⟩
    · rintro ⟨hr,h⟩; exact ⟨lt_of_le_of_ne h (by rintro rfl; omega), by simp [hr,hx,nk]⟩
  rw [he,card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),card_univ,Fintype.card_fin,hx]; simp
lemma layerReg {b : ℕ} (X : V (r+b)) (hx : nk r X.card=r) :
    let d := (univ.filter (fun z : V (r+b) => z < X ∧ nk r z.card=nk r X.card)).card
    let u := (univ.filter (fun z : V (r+b) => X < z ∧ nk r z.card=nk r X.card)).card
    (d=r+1 ∧ u=0) ∨ (d=0 ∧ u=b) := by
  rcases (nk_act _ _).mp hx with h|h
  · right; refine ⟨?_,by simpa using up X h⟩; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro Y _ ⟨hy,hk⟩
    have := card_lt_card hy; have := (nk_act _ _).mp (hk.trans hx); omega
  · left; refine ⟨dn X h,?_⟩; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro Y _ ⟨hy,hk⟩
    have := card_lt_card hy; have := (nk_act _ _).mp (hk.trans hx); omega
lemma encode : Nonempty ((Vec t m × V N) ↪o V (t*m+N)) := by
  classical
  let e : (Fin t × Fin m) ⊕ Fin N ≃ Fin (t*m+N) := Fintype.equivFinOfCardEq (by simp)
  let v (p : Vec t m × V N) (x : (Fin t × Fin m) ⊕ Fin N) := Sum.elim (fun (ij : Fin t × Fin m) => ij.2 ∈ p.1 ij.1) (fun i => i ∈ p.2) x
  let f (p : Vec t m × V N) := (univ.filter (v p)).map e.toEmbedding
  have he {x y} : f x ≤ f y ↔ x ≤ y := by
    change f x ⊆ f y ↔ _; simp only [f, map_subset_map]; constructor
    · intro h; exact ⟨fun i j hj => (mem_filter.mp (h (x := Sum.inl (i,j)) (mem_filter.mpr ⟨mem_univ _,hj⟩))).2,fun j hj => (mem_filter.mp (h (x := Sum.inr j) (mem_filter.mpr ⟨mem_univ _,hj⟩))).2⟩
    · rintro ⟨h1,h2⟩ z hz; obtain ⟨_,hz⟩ := mem_filter.mp hz; refine mem_filter.mpr ⟨mem_univ _,?_⟩; rcases z with ⟨i,j⟩ | j
      · exact h1 i hz
      · exact h2 hz
  exact ⟨OrderEmbedding.ofMapLEIff f (fun _ _ => he)⟩
lemma realized {α : Type*} [PartialOrder α] [DecidableLT α] {n a b : ℕ} (E : α ↪o V n) (T : Finset α)
    (hr : ∀ x ∈ T, let d := (T.filter (fun y => y < x)).card; let u := (T.filter (fun y => x < y)).card; (d=a ∧ u=0) ∨ (d=0 ∧ u=b)) : a*b*T.card ≤ (a+b)*maxContainmentPairs n (a+1) (b+1) := by
  classical
  let F := T.map E.toEmbedding
  have lower (x : α) : (lo F (E x)).card = (T.filter (fun y => y < x)).card := by change ((T.map E.toEmbedding).filter _).card = _; rw [filter_map,card_map]; congr 1; ext y; simp
  have upper' (x : α) : (hi F (E x)).card = (T.filter (fun y => x < y)).card := by change ((T.map E.toEmbedding).filter _).card = _; rw [filter_map,card_map]; congr 1; ext y; simp
  have hF (X) (hx : X ∈ F) : ((lo F X).card=a ∧ (hi F X).card=0) ∨ ((lo F X).card=0 ∧ (hi F X).card=b) := by
    obtain ⟨x,hm,rfl⟩ := Finset.mem_map.mp hx; simpa only [show E.toEmbedding x = E x from rfl,lower,upper'] using hr x hm
  have hf : forkFree (a+1) (b+1) F := by
    intro X hx; rcases hF X hx with ⟨hd,hu⟩|⟨hd,hu⟩
    · exact ⟨hd.trans_lt (Nat.lt_succ_self _),hu.trans_lt (Nat.zero_lt_succ _)⟩
    · exact ⟨hd.trans_lt (Nat.zero_lt_succ _),hu.trans_lt (Nat.lt_succ_self _)⟩
  have bound : containmentPairCount F ≤ maxContainmentPairs n (a+1) (b+1) := le_sup (f := containmentPairCount) (mem_filter.mpr ⟨mem_univ F,hf⟩)
  have point (X) (hx : X ∈ F) : a*b = a*(hi F X).card + b*(lo F X).card := by rcases hF X hx with ⟨h,j⟩|⟨h,j⟩ <;> simp [h,j,Nat.mul_comm]
  have hh := sum_congr rfl point; simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← sum_edges, ← sum_edges'] at hh
  rw [show F.card=T.card from card_map _] at hh; nlinarith [Nat.mul_le_mul_left (a+b) bound]
lemma construct (r b t : ℕ) (ht : 0 < t) : ∃ key : Vec t (r+b) → ℕ, ∀ N, (r+1)*b*(T r key N).card ≤ (r+1+b)*maxContainmentPairs (t*(r+b)+N) (r+2) (b+1) := by
  classical
  obtain ⟨J,hJ⟩ := pivot r ht; obtain ⟨key,mon,hK⟩ := makeKey r (r+b) J
  refine ⟨key,fun N => ?_⟩
  obtain ⟨E⟩ := encode (t:=t) (m:=r+b) (N:=N)
  apply realized (a:=r+1) (b:=b) E; intro x hx
  obtain ⟨hd,hu⟩ := fiber hJ mon hK x hx
  dsimp only; rw [hd,hu]
  exact layerReg _ (hJ (kv r x.1) (mem_filter.mp hx).2.1)
lemma lowerEnd (r b : ℕ) (hb : 0 < b) (v : ℝ) (hv : v < ((r:ℝ)+1)*b/(r+1+b)) : ∀ᶠ n : ℕ in atTop, v < (maxContainmentPairs n (r+2) (b+1):ℝ)/C n := by
  let w : ℝ := ((r:ℝ)+1)*b/(r+1+b); have hw : 0 < w := by dsimp [w]; positivity
  have hd := active_density (r+b) r (by omega)
  have h := (hd.const_mul w).eventually_const_lt (show v < w*1 by simpa [w] using hv)
  obtain ⟨t,ht,ht'⟩ := (h.and (eventually_gt_atTop 0)).exists; obtain ⟨key,hK⟩ := construct r b t ht'
  let d := t*(r+b)
  have ht2 : v < w/(2:ℝ)^d*(active t (r+b) r).card := by dsimp [d]; simpa [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using ht
  have hN := ((densityT (r:=r) key).const_mul (w/(2:ℝ)^d)).eventually_const_lt ht2; obtain ⟨N,hN⟩ := eventually_atTop.mp hN
  filter_upwards [eventually_ge_atTop (d+N)] with n hn
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega); have hq := hN q (by omega); have hK' := hK q
  have ha : (0:ℝ) < C q := by exact_mod_cast cent_pos q
  have ha' : (0:ℝ) < C (d+q) := by exact_mod_cast cent_pos (d+q)
  have hp : (0:ℝ) < 2^d := by positivity
  have hbound : w*((T r key q).card:ℝ) ≤ maxContainmentPairs (d+q) (r+2) (b+1) := by
    dsimp [w]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hh : (((r:ℝ)+1)*b)*((T r key q).card:ℝ) ≤ ((r:ℝ)+1+b)*maxContainmentPairs (d+q) (r+2) (b+1) := by exact_mod_cast hK'
    linarith
  have hcentral : (C (d+q):ℝ) ≤ (2:ℝ)^d*C q := by exact_mod_cast (Nat.add_comm q d ▸ cent_add q d)
  refine lt_of_lt_of_le hq ?_; change w / (2:ℝ)^d * (((T r key q).card:ℝ)/C q) ≤ _
  rw [div_mul_div_comm]; apply div_le_div₀ (by positivity) hbound ha' hcentral
end Contain

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01606.main := by
  rintro (_|a) (_|b) ha hb <;> try omega
  have he : (↑(a+1)-1 : ℝ)*(↑(b+1)-1)/(↑(a+1)+↑(b+1)-2) = (a:ℝ)*b/(a+b) := by push_cast; ring_nf
  rw [he]; apply tendsto_order.mpr; constructor
  · intro v hv; obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    exact Contain.lowerEnd r b (by omega) v (by simpa using hv)
  · exact Contain.upper a b (by omega) (by omega)