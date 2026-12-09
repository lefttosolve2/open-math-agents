import OMAStatements.S_mo_401380

open Finset Filter OMA.S_mo_401380
open scoped Topology
namespace OMA.M401

lemma econs {α : Type*} [DecidableEq α] (U : Finset α) (a : α) (ha : a ∉ U)
    (p : ℝ) (f : Finset α → ℝ) :
    expectation (insert a U) p f =
      (1-p) * expectation U p f + p * expectation U p (fun V => f (insert a V)) := by
  classical
  unfold expectation
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.mul_sum, Finset.mul_sum]
  · congr 1
    · apply sum_congr rfl
      intro V hV
      have h := card_le_card (mem_powerset.mp hV)
      rw [card_insert_of_notMem ha, show U.card + 1 - V.card = (U.card - V.card) + 1 by omega, pow_succ]
      ring
    · apply sum_congr rfl
      intro V hV
      have haV : a ∉ V := fun hm => ha (mem_powerset.mp hV hm)
      rw [card_insert_of_notMem ha, card_insert_of_notMem haV, Nat.add_sub_add_right, pow_succ]
      ring
  · intro V hV W hW he
    have h1 : a ∉ V := fun hm => ha (mem_powerset.mp hV hm)
    have h2 : a ∉ W := fun hm => ha (mem_powerset.mp hW hm)
    simpa [h1, h2] using congrArg (fun Z : Finset α => Z.erase a) he
  · refine disjoint_left.mpr ?_
    intro V hV hI
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hI
    exact ha (mem_powerset.mp hV (mem_insert_self a W))

@[local simp] lemma ezero {α : Type*} (p : ℝ) (f : Finset α → ℝ) : expectation ∅ p f = f ∅ := by
  simp [expectation]

@[local simp] lemma eone {α : Type*} (U : Finset α) (p : ℝ) : expectation U p (fun _ => 1) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih => rw [econs U a ha]; simp [ih]

lemma ele {α : Type*} {U : Finset α} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {f g : Finset α → ℝ} (h : ∀ V ⊆ U, f V ≤ g V) : expectation U p f ≤ expectation U p g :=
  sum_le_sum fun V hV => mul_le_mul_of_nonneg_left (h V (mem_powerset.mp hV))
    (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _))

@[local simp] lemma e0 {α : Type*} (U : Finset α) (p : ℝ) : expectation U p (fun _ => 0) = 0 := by
  simp [expectation]

lemma eadd {α : Type*} (U : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    expectation U p (fun V => f V + g V) = expectation U p f + expectation U p g := by
  simp [expectation, mul_add, sum_add_distrib]

lemma emul {α : Type*} (U : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    expectation U p (fun V => c * f V) = c * expectation U p f := by
  simp [expectation, mul_left_comm, mul_sum]

lemma esum {α β : Type*} (U : Finset α) (p : ℝ) (T : Finset β) (f : β → Finset α → ℝ) :
    expectation U p (fun V => ∑ i ∈ T, f i V) = ∑ i ∈ T, expectation U p (f i) := by
  simp only [expectation, mul_sum]
  exact sum_comm

lemma epmono {α : Type*} (U : Finset α) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (hpq : p ≤ q) (f : Finset α → ℝ) (hf : Monotone f) :
    expectation U p f ≤ expectation U q f := by
  classical
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | insert a U ha ih =>
    rw [econs U a ha, econs U a ha]
    have hfi : Monotone (fun V => f (insert a V)) := fun _ _ h => hf (insert_subset_insert a h)
    have hcmp := ele (U := U) hq (f := f) (g := fun V => f (insert a V)) fun V _ => hf (subset_insert a V)
    calc
      _ ≤ (1-p) * expectation U q f + p * expectation U q (fun V => f (insert a V)) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih f hf) (sub_nonneg.mpr hp.2))
          (mul_le_mul_of_nonneg_left (ih _ hfi) hp.1)
      _ ≤ _ := by
        linear_combination (norm := ring_nf) mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hcmp) <;> simp

lemma harris {α : Type*} (U : Finset α) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (f g : Finset α → ℝ) (hf : Monotone f) (hg : Antitone g) :
    expectation U p (fun V => f V * g V) ≤ expectation U p f * expectation U p g := by
  classical
  induction U using Finset.induction_on generalizing f g with
  | empty => simp
  | insert a U ha ih =>
    simp only [econs U a ha]
    have hfi : Monotone (fun V => f (insert a V)) := fun _ _ h => hf (insert_subset_insert a h)
    have hgi : Antitone (fun V => g (insert a V)) := fun _ _ h => hg (insert_subset_insert a h)
    have hcf := ele (U := U) hp (f := f) (g := fun V => f (insert a V)) fun V _ => hf (subset_insert a V)
    have hcg := ele (U := U) hp (f := fun V => g (insert a V)) (g := g) fun V _ => hg (subset_insert a V)
    calc
      _ ≤ (1-p) * (expectation U p f * expectation U p g) +
          p * (expectation U p (fun V => f (insert a V)) * expectation U p (fun V => g (insert a V))) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih f g hf hg) (sub_nonneg.mpr hp.2))
          (mul_le_mul_of_nonneg_left (ih _ _ hfi hgi) hp.1)
      _ ≤ _ := by
        have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hp.1)
          (mul_nonneg (sub_nonneg.mpr hcf) (sub_nonneg.mpr hcg))
        linear_combination (norm := ring_nf) hh <;> simp

open Classical in
noncomputable def indic (P : Prop) : ℝ := if P then 1 else 0

lemma ind_pos {P : Prop} (h : P) : indic P = 1 := by classical exact if_pos h
lemma ind_neg {P : Prop} (h : ¬ P) : indic P = 0 := by classical exact if_neg h
lemma ind_nonneg (P : Prop) : 0 ≤ indic P := by
  classical
  by_cases h : P <;> simp [indic,h]
lemma ind_le_one (P : Prop) : indic P ≤ 1 := by
  classical
  by_cases h : P <;> simp [indic,h]
lemma ind_mono {P Q : Prop} (h : P → Q) : indic P ≤ indic Q := by
  classical
  by_cases hP : P
  · simp [indic,hP,h hP]
  · simpa [indic,hP] using ind_nonneg Q
lemma ind_compl (P : Prop) : indic (¬ P) + indic P = 1 := by
  classical
  by_cases h : P <;> simp [indic,h]
lemma ind_sum {β : Type*} (T : Finset β) (P : β → Prop) :
    indic (∃ i ∈ T, P i) ≤ ∑ i ∈ T, indic (P i) := by
  classical
  by_cases h : ∃ i ∈ T, P i
  · rw [ind_pos h]
    obtain ⟨i, hi, hPi⟩ := h
    exact (ind_pos hPi).ge.trans (single_le_sum (f := fun i => indic (P i)) (fun i _ => ind_nonneg (P i)) hi)
  · rw [ind_neg h]
    exact sum_nonneg fun i _ => ind_nonneg (P i)

lemma eforce {α : Type*} [DecidableEq α] (U A : Finset α) (hA : A ⊆ U)
    (p : ℝ) (f : Finset α → ℝ) :
    expectation U p (fun V => indic (A ⊆ V) * f V) = p^A.card * expectation U p (fun V => f (A ∪ V)) := by
  classical
  induction U using Finset.induction_on generalizing A f with
  | empty => have h : A = ∅ := subset_empty.mp hA; subst A; simp [indic]
  | insert a U ha ih =>
    rw [econs U a ha, econs U a ha]
    by_cases hm : a ∈ A
    · let B := A.erase a
      have hb : B ⊆ U := by
        intro x hx
        have hh := mem_erase.mp hx
        exact (mem_insert.mp (hA hh.2)).resolve_left hh.1
      have hins : insert a B = A := insert_erase hm
      rw [← hins, card_insert_of_notMem (show a ∉ B from notMem_erase _ _), pow_succ]
      have h0 : expectation U p (fun V => indic (insert a B ⊆ V) * f V) = 0 := by
        unfold expectation
        apply sum_eq_zero
        intro V hV
        have hh : ¬ insert a B ⊆ V := fun h => ha (mem_powerset.mp hV (h (mem_insert_self _ _)))
        simp [indic,hh]
      have h1 (V : Finset α) : (insert a B ⊆ insert a V) ↔ B ⊆ V := by
        simp only [insert_subset_iff, mem_insert_self, true_and]
        constructor
        · intro h x hx
          exact (mem_insert.mp (h hx)).resolve_left (mem_erase.mp hx).1
        · exact fun h => h.trans (subset_insert _ _)
      simp only [h0, mul_zero, zero_add, h1, ih B hb (fun V => f (insert a V)), insert_union]
      have hu : (fun V : Finset α => f (insert a (B ∪ insert a V))) = fun V => f (insert a (B ∪ V)) := by
        funext V; congr 1; ext x; simp
      rw [hu]
      ring
    · have hb : A ⊆ U := fun x hx => (mem_insert.mp (hA hx)).resolve_left (fun he => hm (he ▸ hx))
      have h1 (V : Finset α) : (A ⊆ insert a V) ↔ A ⊆ V := by
        constructor
        · intro h x hx
          exact (mem_insert.mp (h hx)).resolve_left (fun he => hm (he ▸ hx))
        · exact fun h => h.trans (subset_insert _ _)
      simp only [h1, ih A hb f, ih A hb (fun V => f (insert a V))]
      have hu : (fun V : Finset α => f (A ∪ insert a V)) = fun V => f (insert a (A ∪ V)) := by
        funext V; congr 1; ext x; simp
      rw [hu]
      ring

lemma emarg {α : Type*} [DecidableEq α] {U A : Finset α} (hA : A ⊆ U) (p : ℝ) :
    expectation U p (fun V => indic (A ⊆ V)) = p^A.card := by
  simpa using eforce U A hA p (fun _ => 1)

noncomputable def avoid {α β : Type*} (e : β → Finset α) (T : Finset β) (V : Finset α) : ℝ :=
  indic (∀ i ∈ T, ¬ e i ⊆ V)

lemma avoid_anti {α β : Type*} (e : β → Finset α) (T : Finset β) : Antitone (avoid e T) :=
  fun _ _ h => ind_mono fun hh i hi h' => hh i hi (h'.trans h)

set_option maxHeartbeats 800000 in
lemma janson {α β : Type*} [DecidableEq α] [DecidableEq β] {U : Finset α} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (e : β → Finset α) (T : Finset β) (m : ℕ)
    (he : ∀ i ∈ T, e i ⊆ U ∧ (e i).card = m)
    (hd : ∀ i ∈ T, ∑ j ∈ T.filter (fun j => j ≠ i ∧ ¬ Disjoint (e i) (e j)),
        p^(e i ∪ e j).card ≤ p^m / 2) :
    expectation U p (avoid e T) ≤ Real.exp (-(p^m / 2) * T.card) := by
  classical
  have hmain (R : Finset β) (hR : R ⊆ T) :
      expectation U p (avoid e R) ≤ Real.exp (-(p^m / 2) * R.card) := by
    induction R using Finset.induction_on with
    | empty =>
      have hh : avoid e ∅ = fun _ => 1 := by
        funext V
        exact ind_pos (by simp)
      simp [hh]
    | insert i R hi ih =>
      have hit : i ∈ T := hR (mem_insert_self _ _)
      have hRt : R ⊆ T := (subset_insert _ _).trans hR
      let B := R.filter (fun j => Disjoint (e i) (e j))
      let D := R.filter (fun j => ¬ Disjoint (e i) (e j))
      let X : Finset α → ℝ := fun V => indic (e i ⊆ V) * avoid e R V
      let Y : Finset α → ℝ := fun V => indic (e i ⊆ V) * avoid e B V
      let Z : β → Finset α → ℝ := fun j V => indic (e i ∪ e j ⊆ V) * avoid e B V
      have hY : expectation U p Y = p^m * expectation U p (avoid e B) := by
        unfold Y
        rw [eforce _ _ (he i hit).1, (he i hit).2]
        congr 1
        apply congrArg (expectation U p)
        funext V
        apply congrArg indic
        apply propext
        refine forall₂_congr fun j hj => not_congr ?_
        have hdj := (mem_filter.mp (show j ∈ B from hj)).2
        refine ⟨fun h a ha => ?_, fun h => h.trans subset_union_right⟩
        exact (mem_union.mp (h ha)).resolve_left (fun hai => disjoint_left.mp hdj hai ha)
      have hZ (j : β) (hj : j ∈ D) :
          expectation U p (Z j) ≤ p^(e i ∪ e j).card * expectation U p (avoid e B) := by
        unfold Z
        refine (harris U hp _ _ (fun _ _ hh => ind_mono fun h => h.trans hh) (avoid_anti e B)).trans_eq ?_
        rw [emarg (union_subset (he i hit).1 (he j (hRt (mem_filter.mp hj).1)).1)]
      have hDX : ∀ V ⊆ U, Y V ≤ X V + ∑ j ∈ D, Z j V := by
        intro V _
        have hx : 0 ≤ X V := mul_nonneg (ind_nonneg _) (ind_nonneg _)
        have hz (j : β) : 0 ≤ Z j V := mul_nonneg (ind_nonneg _) (ind_nonneg _)
        have hsum : 0 ≤ ∑ j ∈ D, Z j V := sum_nonneg fun j _ => hz j
        by_cases hIV : e i ⊆ V
        · by_cases hBV : ∀ j ∈ B, ¬ e j ⊆ V
          · have hy : Y V = 1 := by unfold Y avoid; rw [ind_pos hIV, ind_pos hBV, mul_one]
            rw [hy]
            by_cases hRV : ∀ j ∈ R, ¬ e j ⊆ V
            · have hxx : X V = 1 := by unfold X avoid; rw [ind_pos hIV, ind_pos hRV, mul_one]
              rw [hxx]; linarith
            · push Not at hRV
              obtain ⟨j,hj,hjV⟩ := hRV
              have hjD : j ∈ D := mem_filter.mpr ⟨hj, fun hdj => hBV j (mem_filter.mpr ⟨hj,hdj⟩) hjV⟩
              have hzj : Z j V = 1 := by unfold Z avoid; rw [ind_pos (union_subset hIV hjV), ind_pos hBV, mul_one]
              have hh := single_le_sum (f := fun k => Z k V) (fun k _ => hz k) hjD
              rw [hzj] at hh
              linarith
          · have hy : Y V = 0 := by unfold Y avoid; rw [ind_neg hBV, mul_zero]
            rw [hy]; exact add_nonneg hx hsum
        · have hy : Y V = 0 := by unfold Y; rw [ind_neg hIV, zero_mul]
          rw [hy]; exact add_nonneg hx hsum
      have hD : ∑ j ∈ D, p^(e i ∪ e j).card ≤ p^m/2 := by
        refine (sum_le_sum_of_subset_of_nonneg (s := D) (t := T.filter _) ?_ (fun j _ _ => pow_nonneg hp.1 _)).trans (hd i hit)
        intro j hj
        obtain ⟨hjR,hjd⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hRt hjR, fun h => hi (h ▸ hjR), hjd⟩
      have hB0 : 0 ≤ expectation U p (avoid e B) := (e0 U p).ge.trans (ele hp fun _ _ => ind_nonneg _)
      have hBR : expectation U p (avoid e R) ≤ expectation U p (avoid e B) :=
        ele hp fun _ _ => ind_mono fun h j hj => h j (mem_filter.mp hj).1
      have hsum : ∑ j ∈ D, expectation U p (Z j) ≤ p^m / 2 * expectation U p (avoid e B) := by
        refine (sum_le_sum hZ).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hD hB0
      have hX : p^m/2 * expectation U p (avoid e R) ≤ expectation U p X := by
        have hh := ele hp hDX
        rw [eadd, esum, hY] at hh
        have hpm : 0 ≤ p^m/2 := div_nonneg (pow_nonneg hp.1 m) (by norm_num)
        have hh' := mul_le_mul_of_nonneg_left hBR hpm
        linarith
      have hsplit : expectation U p (avoid e (insert i R)) + expectation U p X = expectation U p (avoid e R) := by
        rw [← eadd]
        congr 1
        funext V
        by_cases hIV : e i ⊆ V <;> by_cases hRV : ∀ j ∈ R, ¬ e j ⊆ V <;>
          simp [X, avoid, indic, hIV, hRV]
      have hR0 : 0 ≤ expectation U p (avoid e R) := (e0 U p).ge.trans (ele hp fun _ _ => ind_nonneg _)
      calc
        _ ≤ (1-p^m/2) * expectation U p (avoid e R) := by linarith
        _ ≤ Real.exp (-(p^m/2)) * expectation U p (avoid e R) := by
          apply mul_le_mul_of_nonneg_right _ hR0
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p^m/2))
        _ ≤ Real.exp (-(p^m/2)) * Real.exp (-(p^m/2) * R.card) :=
          mul_le_mul_of_nonneg_left (ih hRt) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]; congr 1; ring
  exact hmain T (Subset.refl _)

lemma edge_sub {α : Type*} {K L : Finset α} (h : K ⊆ L) : edges K ⊆ edges L := by
  intro e he
  obtain ⟨hh, hc⟩ := mem_powersetCard.mp he
  exact mem_powersetCard.mpr ⟨hh.trans h, hc⟩

lemma edge_card {α : Type*} (K : Finset α) : (edges K).card = K.card.choose 2 := card_powersetCard _ _

lemma edge_inter {α : Type*} [DecidableEq α] (K L : Finset α) : edges K ∩ edges L = edges (K ∩ L) := by
  ext e
  simp only [edges, mem_powersetCard, mem_inter, subset_inter_iff]
  tauto

lemma choose_real (t : ℕ) (ht : 1 ≤ t) : 2 * (t.choose 2 : ℝ) = (t : ℝ) * (t - 1 : ℝ) := by
  have h := Nat.choose_succ_right_eq t 1
  norm_num at h
  have he : ((t-1 : ℕ):ℝ) = (t:ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
  rw [← he]
  exact_mod_cast (show 2 * t.choose 2 = t * (t - 1) by simpa [Nat.mul_comm] using h)

lemma critical_power (x : ℝ) (hx : 0 ≤ x) (t : ℕ) (ht : 1 ≤ t) :
    (x ^ (2/(t:ℝ))) ^ (t.choose 2) = x ^ (t-1) := by
  have ht0 : (t:ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast, Nat.cast_sub ht, Nat.cast_one]
  congr 1
  field_simp
  nlinarith [choose_real t ht]

noncomputable def scale (t : ℕ) (C : ℝ) (n : ℕ) : ℝ := C / (n:ℝ) ^ (2/(t:ℝ))
abbrev whole (n : ℕ) : Finset (Fin n) := univ

lemma overlap_count {n t r : ℕ} (S K : Finset (Fin n)) (hK : K.card = t) :
    ((S.powersetCard t).filter (fun L => (K ∩ L).card = r)).card ≤ 2^t * n^(t-r) := by
  classical
  have h : ((S.powersetCard t).filter (fun L => (K ∩ L).card = r)).card ≤
      (K.powerset ×ˢ (whole n).powersetCard (t-r)).card := by
    apply card_le_card_of_injOn (fun L => (K ∩ L, L \ K))
    · intro L hL
      have hL' := mem_filter.mp (show L ∈ (S.powersetCard t).filter _ from hL)
      have hLc := (mem_powersetCard.mp hL'.1).2
      have he : L \ K = L \ (L ∩ K) := by ext x; simp [Finset.mem_sdiff]
      have hc : (L \ K).card + (K ∩ L).card = L.card := by
        rw [he, inter_comm K L]
        exact card_sdiff_add_card_eq_card inter_subset_left
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_left,
        mem_powersetCard.mpr ⟨subset_univ _, by change (L \ K).card = t-r; omega⟩⟩
    · intro A _ B _ hAB
      have hi : K ∩ A = K ∩ B := congrArg Prod.fst hAB
      have hd : A \ K = B \ K := congrArg Prod.snd hAB
      ext x
      have hx := Finset.ext_iff.mp hi x
      have hy := Finset.ext_iff.mp hd x
      simp only [mem_inter, Finset.mem_sdiff] at hx hy
      tauto
  refine h.trans ?_
  simp only [card_product, card_powerset, card_powersetCard, hK, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

lemma overlaps {n t : ℕ} (S K : Finset (Fin n)) (hK : K.card = t) {q : ℝ} (hq : 0 ≤ q) :
    ∑ L ∈ (S.powersetCard t).filter (fun L => L ≠ K ∧ ¬ Disjoint (edges K) (edges L)),
      q^(edges K ∪ edges L).card ≤
    q^(t.choose 2) * ∑ r ∈ Ico 2 t, (2^t * (n:ℝ)^(t-r)) * q^(t.choose 2 - r.choose 2) := by
  classical
  let T := (S.powersetCard t).filter (fun L => L ≠ K ∧ ¬ Disjoint (edges K) (edges L))
  change ∑ L ∈ T, _ ≤ _
  have hmap : ∀ L ∈ T, (K ∩ L).card ∈ Ico 2 t := by
    intro L hL
    obtain ⟨hLc, hne, hnd⟩ := mem_filter.mp hL
    have hLc' := (mem_powersetCard.mp hLc).2
    have h1 : 2 ≤ (K ∩ L).card := by
      by_contra! hh
      apply hnd
      rw [Finset.disjoint_iff_inter_eq_empty, edge_inter, ← card_eq_zero, edge_card]
      exact Nat.choose_eq_zero_of_lt hh
    have h2 : (K ∩ L).card ≤ t := hK ▸ card_le_card inter_subset_left
    refine mem_Ico.mpr ⟨h1, lt_of_le_of_ne h2 ?_⟩
    intro he
    have ha : K ∩ L = K := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hb : K ∩ L = L := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (hb.symm.trans ha)
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hrt := (mem_Ico.mp hr).2.le
  have hrc : r.choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 hrt
  let B := T.filter (fun L => (K ∩ L).card = r)
  have hc : (B.card : ℝ) ≤ 2^t * (n:ℝ)^(t-r) := by
    exact_mod_cast (card_le_card (show B ⊆ (S.powersetCard t).filter (fun L => (K ∩ L).card = r) from
      fun L hL => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hL).1).1, (mem_filter.mp hL).2⟩)).trans
        (overlap_count S K hK)
  calc
    ∑ L ∈ B, q^(edges K ∪ edges L).card = ∑ _L ∈ B, q^(t.choose 2) * q^(t.choose 2 - r.choose 2) := by
      refine sum_congr rfl fun L hL => ?_
      have hLc := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hL).1).1).2
      have hI : ((edges K) ∩ (edges L)).card = r.choose 2 := by rw [edge_inter, edge_card, (mem_filter.mp hL).2]
      have h := card_union_add_card_inter (edges K) (edges L)
      rw [edge_card, edge_card, hK, hLc, hI] at h
      rw [← pow_add, show (edges K ∪ edges L).card = t.choose 2 + (t.choose 2 - r.choose 2) by omega]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (2^t * (n:ℝ)^(t-r)) * (q^(t.choose 2) * q^(t.choose 2 - r.choose 2)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

lemma decay (t r : ℕ) (hr : 2 ≤ r) (ht : r < t) (C : ℝ) :
    Tendsto (fun n : ℕ => (2^t * (n:ℝ)^(t-r)) * (scale t C n)^(t.choose 2 - r.choose 2)) atTop (𝓝 0) := by
  let d := t.choose 2 - r.choose 2
  let b := ((t:ℝ)-r) * ((r:ℝ)-1) / t
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hrt : (r:ℝ) < t := by exact_mod_cast ht
  have hr1 : (1:ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hb : 0 < b := div_pos (mul_pos (sub_pos.mpr hrt) (sub_pos.mpr hr1)) ht0
  have he : ((t-r : ℕ):ℝ) - (2/(t:ℝ)) * (d:ℝ) = -b := by
    dsimp [d,b]
    rw [Nat.cast_sub ht.le, Nat.cast_sub (Nat.choose_le_choose 2 ht.le)]
    field_simp
    nlinarith [choose_real t (by omega), choose_real r (by omega)]
  have hlim : Tendsto (fun n : ℕ => (2^t * C^d) * (n:ℝ)^(-b)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  change _ = (2^t * (n:ℝ)^(t-r)) * (C / (n:ℝ)^(2/(t:ℝ)))^d
  rw [← he, Real.rpow_sub hn0, Real.rpow_natCast, Real.rpow_mul_natCast hn0.le, div_pow]
  ring

lemma total_decay (t : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => ∑ r ∈ Ico 2 t, (2^t * (n:ℝ)^(t-r)) * (scale t C n)^(t.choose 2 - r.choose 2)) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (Ico 2 t) (fun r hr => decay t r (mem_Ico.mp hr).1 (mem_Ico.mp hr).2 C)

lemma cover_count (n t : ℕ) (ht : 0 < t) (ε : ℝ) (G : Finset (Finset (Fin n))) :
    ((1-ε)*n) * indic (covers n t ε G) ≤ (t:ℝ) * ∑ K ∈ (whole n).powersetCard t, indic (edges K ⊆ G) := by
  classical
  by_cases h : covers n t ε G
  · rw [ind_pos h, mul_one]
    let T := ((whole n).powersetCard t).filter (fun K => edges K ⊆ G)
    let A := T.biUnion id
    let S := whole n \ A
    have hS : (S.card : ℝ) < ε*n := by
      by_contra! hn
      obtain ⟨K, hKS, hKG⟩ := h S hn
      have hK : K ∈ T := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hKS).2⟩,hKG⟩
      have hne : K.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hKS).2]; exact ht)
      obtain ⟨x,hx⟩ := hne
      have hxA : x ∈ A := mem_biUnion.mpr ⟨K,hK,hx⟩
      exact (Finset.mem_sdiff.mp ((mem_powersetCard.mp hKS).1 hx)).2 hxA
    have hpart : (S.card:ℝ) + A.card = n := by
      have hh := card_sdiff_add_card_eq_card (subset_univ A)
      exact_mod_cast (show S.card + A.card = n from by simpa [S] using hh)
    have hA : (A.card:ℝ) ≤ (t:ℝ) * T.card := by
      have hh : A.card ≤ ∑ K ∈ T, K.card := card_biUnion_le
      have hh' : ∑ K ∈ T, K.card = t*T.card := by
        calc
          _ = ∑ _K ∈ T, t := sum_congr rfl fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
          _ = _ := by simp [Nat.mul_comm]
      rw [hh'] at hh
      exact_mod_cast hh
    have hT : (T.card:ℝ) = ∑ K ∈ (whole n).powersetCard t, indic (edges K ⊆ G) := by
      calc
        (T.card:ℝ) = ∑ _K ∈ T, (1:ℝ) := by simp
        _ = _ := by
          dsimp only [T]
          rw [sum_filter]
          refine sum_congr rfl fun K _ => ?_
          by_cases hK : edges K ⊆ G
          · rw [if_pos hK, ind_pos hK]
          · rw [if_neg hK, ind_neg hK]
    rw [hT] at hA
    linarith
  · rw [ind_neg h, mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun K _ => ind_nonneg _)

lemma choose_lb {n t : ℕ} (S : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hS : ε*n ≤ S.card) (ht : (2:ℝ)*t ≤ ε*n) :
    (ε/2)^t * (n:ℝ)^t ≤ (t.factorial:ℝ) * (S.powersetCard t).card := by
  have hst : t ≤ S.card + 1 := by exact_mod_cast (show (t:ℝ) ≤ (S.card:ℝ) + 1 by linarith)
  have hsmall : ε/2 * n ≤ ((S.card+1-t : ℕ):ℝ) := by
    rw [Nat.cast_sub hst, Nat.cast_add, Nat.cast_one]
    linarith
  have hn := Nat.pow_sub_le_descFactorial S.card t
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← card_powersetCard] at hn
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hsmall _).trans (by exact_mod_cast hn)

lemma prob_mem (n t : ℕ) (ε : ℝ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) : probability n t ε p ∈ Set.Icc 0 1 := by
  change expectation (edges (whole n)) p (fun G => indic (covers n t ε G)) ∈ _
  exact ⟨(e0 _ _).ge.trans (ele hp fun _ _ => ind_nonneg _), (ele hp fun _ _ => ind_le_one _).trans_eq (eone _ _)⟩

lemma prob_mono (n t : ℕ) (ε : ℝ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hpq : p ≤ q) :
    probability n t ε p ≤ probability n t ε q := by
  exact epmono (edges (whole n)) hp hq hpq (fun G => indic (covers n t ε G))
    (fun _ _ h => ind_mono fun hc S hS => by obtain ⟨K,hK,hG⟩ := hc S hS; exact ⟨K,hK,hG.trans h⟩)

lemma power_split {n t : ℕ} (ht : 1 ≤ t) : (n:ℝ)^t = (n:ℝ)^(t-1) * n := by
  rw [← pow_succ, show t-1+1=t by omega]

lemma lower (t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : ε < 1) (p : ℕ → ℝ)
    (hp : ∀ n, p n ∈ Set.Icc 0 1) (h : Tendsto (fun n => p n * (n:ℝ)^(2/(t:ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n => probability n t ε (p n)) atTop (𝓝 0) := by
  classical
  have hm : 0 < t.choose 2 := Nat.choose_pos (by omega)
  have hlim : Tendsto (fun n => (t:ℝ)/(1-ε) * (p n * (n:ℝ)^(2/(t:ℝ)))^(t.choose 2)) atTop (𝓝 0) := by
    simpa [zero_pow hm.ne'] using tendsto_const_nhds.mul (h.pow (t.choose 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => (prob_mem n t ε (hp n)).1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let U := edges (whole n)
    let T := (whole n).powersetCard t
    have hh := ele (hp n) (U := U) fun G _ => cover_count n t (by omega) ε G
    rw [emul, emul, esum] at hh
    change (1-ε) * n * probability n t ε (p n) ≤ (t:ℝ) * ∑ K ∈ T, _ at hh
    have he : ∀ K ∈ T, expectation U (p n) (fun G => indic (edges K ⊆ G)) = (p n)^(t.choose 2) := by
      intro K hK
      rw [emarg (edge_sub (subset_univ K)), edge_card, (mem_powersetCard.mp hK).2]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin] at hh
    have hch : (n.choose t:ℝ) ≤ (n:ℝ)^t := by exact_mod_cast Nat.choose_le_pow n t
    have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch (pow_nonneg (hp n).1 (t.choose 2))) (show (0:ℝ) ≤ t by positivity)
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hε0 : 0 < 1-ε := sub_pos.mpr hε
    apply le_of_mul_le_mul_left _ (mul_pos hε0 hn0)
    rw [mul_pow, critical_power _ hn0.le t (by omega)]
    calc
      _ ≤ (t:ℝ) * ((n:ℝ)^t * (p n)^(t.choose 2)) := hh.trans hh'
      _ = _ := by rw [power_split (by omega : 1 ≤ t)]; field_simp

lemma union_fail (n t : ℕ) (ε : ℝ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ S : Finset (Fin n), ε*n ≤ S.card → expectation (edges (whole n)) p (avoid edges (S.powersetCard t)) ≤ b) :
    1 - probability n t ε p ≤ 2^n * b := by
  classical
  let U := edges (whole n)
  let T := (whole n).powerset.filter (fun S => ε*n ≤ S.card)
  have hcomp : expectation U p (fun G => indic (¬ covers n t ε G)) + probability n t ε p = 1 := by
    change _ + expectation U p (fun G => indic (covers n t ε G)) = _
    rw [← eadd, ← eone U p]
    congr 1
    funext G
    exact ind_compl _
  have hpt (G : Finset (Finset (Fin n))) : indic (¬ covers n t ε G) ≤ ∑ S ∈ T, avoid edges (S.powersetCard t) G := by
    refine (ind_mono ?_).trans (ind_sum T (fun S => ∀ K ∈ S.powersetCard t, ¬ edges K ⊆ G))
    intro hG
    unfold covers at hG
    push Not at hG
    obtain ⟨S,hS,hK⟩ := hG
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hS⟩,hK⟩
  have hc : (T.card:ℝ) ≤ 2^n := by
    have hh := card_filter_le (s := (whole n).powerset) (p := fun S => ε*n ≤ S.card)
    rw [card_powerset, card_univ, Fintype.card_fin] at hh
    exact_mod_cast hh
  calc
    _ = expectation U p (fun G => indic (¬ covers n t ε G)) := by linarith
    _ ≤ ∑ S ∈ T, expectation U p (avoid edges (S.powersetCard t)) := by rw [← esum]; exact ele hp fun G _ => hpt G
    _ ≤ ∑ _S ∈ T, b := sum_le_sum fun S hS => h S (mem_filter.mp hS).2
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hb

set_option maxHeartbeats 800000 in
lemma upper (t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) (p : ℕ → ℝ)
    (hp : ∀ n, p n ∈ Set.Icc 0 1) (h : Tendsto (fun n => p n * (n:ℝ)^(2/(t:ℝ))) atTop atTop) :
    Tendsto (fun n => probability n t ε (p n)) atTop (𝓝 1) := by
  classical
  let C := max 1 (4 * (t.factorial:ℝ) / (ε/2)^t)
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hcoef : 4 * (t.factorial:ℝ) ≤ C^(t.choose 2) * (ε/2)^t := by
    have hc : C ≤ C^(t.choose 2) := by
      calc
        C = C^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hC (Nat.choose_pos (by omega))
    exact (div_le_iff₀ (show 0 < (ε/2)^t by positivity)).mp ((show 4 * (t.factorial:ℝ) / (ε/2)^t ≤ C from le_max_right _ _).trans hc)
  have hD := (total_decay t C).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hnlarge : ∀ᶠ n : ℕ in atTop, (2:ℝ)*t ≤ ε*n := by
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) (2*t/ε)] with n hn
    exact (div_le_iff₀ hε).mp hn |>.trans_eq (mul_comm _ _)
  have hbnd : ∀ᶠ n : ℕ in atTop, 1-probability n t ε (p n) ≤ Real.exp (-(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ), tendsto_atTop.mp h C, hD, hnlarge] with n hn hnp hnd hnl
    have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let q := scale t C n
    have hq0 : 0 ≤ q := div_nonneg hC0 (Real.rpow_nonneg hnpos.le _)
    have hqp : q ≤ p n := (div_le_iff₀ (Real.rpow_pos_of_pos hnpos _)).mpr hnp
    have hq : q ∈ Set.Icc 0 1 := ⟨hq0,hqp.trans (hp n).2⟩
    have hx := union_fail n t ε hq (Real.exp (-2*(n:ℝ))) (Real.exp_nonneg _) ?_
    · calc
        _ ≤ 1-probability n t ε q := sub_le_sub_left (prob_mono n t ε hq (hp n) hqp) _
        _ ≤ _ := hx
        _ ≤ _ := by
          have hh : (2:ℝ) ≤ Real.exp 1 := by
            convert Real.add_one_le_exp (1:ℝ) using 1 <;> norm_num
          calc
            _ ≤ (Real.exp 1)^n * Real.exp (-2*(n:ℝ)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh _) (Real.exp_nonneg _)
            _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    · intro S hS
      have hf := choose_lb S hε hS hnl
      have hpot : q^(t.choose 2) * (n:ℝ)^t = C^(t.choose 2) * n := by
        unfold q scale
        rw [div_pow, critical_power _ hnpos.le t (by omega), power_split (by omega : 1 ≤ t)]
        field_simp
      have hrate : 2*(n:ℝ) ≤ (q^(t.choose 2)/2) * (S.powersetCard t).card := by
        have hh := mul_le_mul_of_nonneg_left hf (pow_nonneg hq0 (t.choose 2))
        have hh' := mul_le_mul_of_nonneg_right hcoef hnpos.le
        have hfac : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
        rw [show q^(t.choose 2) * ((ε/2)^t * (n:ℝ)^t) = (ε/2)^t * (q^(t.choose 2) * (n:ℝ)^t) by ring, hpot] at hh
        apply le_of_mul_le_mul_left _ hfac
        nlinarith
      refine (janson hq edges (S.powersetCard t) (t.choose 2) ?_ ?_).trans (Real.exp_le_exp.mpr (by linarith))
      · intro K hK
        exact ⟨edge_sub (subset_univ K), (edge_card K).trans (congrArg (fun x : ℕ => x.choose 2) (mem_powersetCard.mp hK).2)⟩
      · intro K hK
        refine (overlaps S K (mem_powersetCard.mp hK).2 hq0).trans ?_
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (show ∑ r ∈ Ico 2 t, (2^t * (n:ℝ)^(t-r)) * q^(t.choose 2 - r.choose 2) ≤ 1/2 from le_of_lt hnd) (pow_nonneg hq0 _)
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun n => 1-probability n t ε (p n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => sub_nonneg.mpr (prob_mem n t ε (hp n)).2) hbnd
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz

end OMA.M401

theorem OMA.solution : type_of% @OMA.S_mo_401380.main := by
  intro t ht ε hε hε' p hp
  exact ⟨OMA.M401.lower t ht ε hε' p hp, OMA.M401.upper t ht ε hε p hp⟩