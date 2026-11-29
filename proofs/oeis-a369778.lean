import OMAStatements.S_oeis_a369778

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a369778.Proof

open scoped BigOperators Topology
open Filter Finset Classical

abbrev Rel (n : ℕ) := Fin n → Fin n → Bool

def IsStrict {α : Type*} (r : α → α → Bool) : Prop :=
  (∀ x, r x x = false) ∧ (∀ x y z, r x y = true → r y z = true → r x z = true)

def IsPreorder {α : Type*} (r : α → α → Bool) : Prop :=
  (∀ x, r x x = true) ∧ (∀ x y z, r x y = true → r y z = true → r x z = true)

def IsA {α : Type*} (r : α → α → Bool) : Prop :=
  (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
  (∀ x y, r x y = true → (r x x = true ↔ r y y = true))

noncomputable def strictSet (n : ℕ) : Finset (Rel n) :=
  Finset.univ.filter IsStrict

noncomputable def preorderSet (n : ℕ) : Finset (Rel n) :=
  Finset.univ.filter IsPreorder

noncomputable def aSet (n : ℕ) : Finset (Rel n) :=
  Finset.univ.filter IsA

noncomputable def Q (n : ℕ) : ℕ := (preorderSet n).card

lemma b_eq_card (n : ℕ) : b n = (strictSet n).card := by
  unfold b strictSet IsStrict
  congr 1
  ext r
  simp

lemma a_eq_card (n : ℕ) : a n = (aSet n).card := by
  unfold a aSet IsA
  congr 1
  ext r
  simp

lemma b_pos (n : ℕ) : 0 < b n := by
  rw [b_eq_card]
  exact Finset.card_pos.mpr ⟨fun _ _ => false, by simp [strictSet, IsStrict]⟩

lemma b_zero : b 0 = 1 := by
  rw [b_eq_card]
  have : strictSet 0 = Finset.univ := by
    ext r; simp [strictSet, IsStrict]
  rw [this, Finset.card_univ]
  simp [Rel]

lemma Q_zero : Q 0 = 1 := by
  unfold Q
  have : preorderSet 0 = Finset.univ := by
    ext r; simp [preorderSet, IsPreorder]
  rw [this, Finset.card_univ]
  simp [Rel]

lemma b_le_two_pow_sq (n : ℕ) : b n ≤ 2 ^ (n ^ 2) := by
  rw [b_eq_card]
  calc (strictSet n).card ≤ (Finset.univ : Finset (Rel n)).card := Finset.card_le_univ _
    _ = Fintype.card (Rel n) := Finset.card_univ
    _ = 2 ^ (n ^ 2) := by
        simp [Rel, Fintype.card_bool, Fintype.card_fin, pow_mul, sq]

lemma card_le_card_of_inj {α β : Type*} {s : Finset α} {t : Finset β} (f : α → β)
    (hmaps : ∀ a ∈ s, f a ∈ t)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, f a₁ = f a₂ → a₁ = a₂) :
    s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f (fun a ha => hmaps a (Finset.mem_coe.mp ha))
    (fun a₁ ha₁ a₂ ha₂ h => hinj a₁ (Finset.mem_coe.mp ha₁) a₂ (Finset.mem_coe.mp ha₂) h)

lemma IsStrict.asym {α : Type*} {r : α → α → Bool} (hr : IsStrict r) {x y : α}
    (hxy : r x y = true) : r y x = false := by
  cases hyx : r y x
  · rfl
  · exfalso
    have := hr.2 x y x hxy hyx
    rw [hr.1 x] at this
    exact Bool.false_ne_true this

/-! ### Part 1: Exact Decomposition of `a n` and Bounds on `Q n` -/

lemma b_le_Q (n : ℕ) : b n ≤ Q n := by
  rw [b_eq_card, Q]
  refine card_le_card_of_inj (fun r x y => decide (x = y) || r x y) ?_ ?_
  · intro r hr
    simp only [strictSet, mem_filter, mem_univ, true_and] at hr
    simp only [preorderSet, mem_filter, mem_univ, true_and, IsPreorder]
    refine ⟨fun x => by simp, fun x y z hxy hyz => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hxy hyz ⊢
    rcases hxy with rfl | hxy <;> rcases hyz with rfl | hyz
    · exact Or.inl rfl
    · exact Or.inr hyz
    · exact Or.inr hxy
    · exact Or.inr (hr.2 x y z hxy hyz)
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [strictSet, mem_filter, mem_univ, true_and] at hr₁ hr₂
    funext x y
    by_cases hxy : x = y
    · subst hxy; rw [hr₁.1, hr₂.1]
    · have h := congr_fun (congr_fun heq x) y
      simpa [hxy] using h

lemma a_eq_sum (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), n.choose k * Q k * b (n - k) := by
  rw [a_eq_card]
  let refSet : Rel n → Finset (Fin n) := fun r => Finset.univ.filter (fun x => r x x = true)
  have hfib : (aSet n).card =
      ∑ E : Finset (Fin n), ((aSet n).filter (fun r => refSet r = E)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := refSet) (t := Finset.univ) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hE : ∀ E : Finset (Fin n),
      ((aSet n).filter (fun r => refSet r = E)).card = Q E.card * b (n - E.card) := by
    intro E
    rw [Q, b_eq_card, ← Finset.card_product]
    let e₁ : Fin E.card ≃ E := (E.orderIsoOfFin rfl).toEquiv
    have hEc : Eᶜ.card = n - E.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    let e₂ : Fin (n - E.card) ≃ ↥(Eᶜ) := (Eᶜ.orderIsoOfFin hEc).toEquiv
    refine Finset.card_bij
      (fun r _ =>
        ((fun i j => r (e₁ i).1 (e₁ j).1), (fun i j => r (e₂ i).1 (e₂ j).1)))
      ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, aSet, mem_univ, true_and] at hr
      rcases hr with ⟨⟨htrans, hbal⟩, href⟩
      have hmem : ∀ x, r x x = true ↔ x ∈ E := by
        intro x; rw [← href]; simp [refSet]
      simp only [mem_product, preorderSet, strictSet, mem_filter, mem_univ, true_and,
        IsPreorder, IsStrict]
      refine ⟨⟨fun i => (hmem _).mpr (e₁ i).2, fun i j k => htrans _ _ _⟩,
        ⟨fun i => ?_, fun i j k => htrans _ _ _⟩⟩
      have hnot : (e₂ i).1 ∉ E := Finset.mem_compl.mp (e₂ i).2
      cases h : r (e₂ i).1 (e₂ i).1
      · rfl
      · exact absurd ((hmem _).mp h) hnot
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [mem_filter, aSet, mem_univ, true_and] at hr₁ hr₂
      have hmem₁ : ∀ x, r₁ x x = true ↔ x ∈ E := fun x => by rw [← hr₁.2]; simp [refSet]
      have hmem₂ : ∀ x, r₂ x x = true ↔ x ∈ E := fun x => by rw [← hr₂.2]; simp [refSet]
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext x y
      by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
      · have := congr_fun (congr_fun h1 (e₁.symm ⟨x, hx⟩)) (e₁.symm ⟨y, hy⟩)
        simpa using this
      · cases h₁ : r₁ x y
        · cases h₂ : r₂ x y
          · rfl
          · exfalso; exact hy ((hmem₂ y).mp ((hr₂.1.2 x y h₂).mp ((hmem₂ x).mpr hx)))
        · exfalso; exact hy ((hmem₁ y).mp ((hr₁.1.2 x y h₁).mp ((hmem₁ x).mpr hx)))
      · cases h₁ : r₁ x y
        · cases h₂ : r₂ x y
          · rfl
          · exfalso; exact hx ((hmem₂ x).mp ((hr₂.1.2 x y h₂).mpr ((hmem₂ y).mpr hy)))
        · exfalso; exact hx ((hmem₁ x).mp ((hr₁.1.2 x y h₁).mpr ((hmem₁ y).mpr hy)))
      · have hx' : x ∈ Eᶜ := by simpa using hx
        have hy' : y ∈ Eᶜ := by simpa using hy
        have := congr_fun (congr_fun h2 (e₂.symm ⟨x, hx'⟩)) (e₂.symm ⟨y, hy'⟩)
        simpa using this
    · intro p hp
      rcases p with ⟨q, s⟩
      simp only [mem_product, preorderSet, strictSet, mem_filter, mem_univ, true_and,
        IsPreorder, IsStrict] at hp
      rcases hp with ⟨hq, hs⟩
      let r : Rel n := fun x y =>
        if hx : x ∈ E then
          if hy : y ∈ E then q (e₁.symm ⟨x, hx⟩) (e₁.symm ⟨y, hy⟩) else false
        else
          if hy : y ∈ E then false
          else s (e₂.symm ⟨x, by simpa using hx⟩) (e₂.symm ⟨y, by simpa using hy⟩)
      refine ⟨r, ?_, ?_⟩
      · simp only [mem_filter, aSet, mem_univ, true_and, IsA]
        refine ⟨⟨fun x y z hxy hyz => ?_, fun x y hxy => ?_⟩, ?_⟩
        · dsimp only [r] at hxy hyz ⊢
          by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> by_cases hz : z ∈ E <;>
            simp [hx, hy, hz] at hxy hyz ⊢
          · exact hq.2 _ _ _ hxy hyz
          · exact hs.2 _ _ _ hxy hyz
        · dsimp only [r] at hxy ⊢
          by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy, hq.1, hs.1] at hxy ⊢
        · ext x
          simp only [refSet, mem_filter, mem_univ, true_and, r]
          by_cases hx : x ∈ E <;> simp [hx, hq.1, hs.1]
      · refine Prod.ext ?_ ?_
        · funext i j
          simp [r, (e₁ i).2, (e₁ j).2]
        · funext i j
          have hi : (e₂ i).1 ∉ E := Finset.mem_compl.mp (e₂ i).2
          have hj : (e₂ j).1 ∉ E := Finset.mem_compl.mp (e₂ j).2
          simp [r, hi, hj]
  simp_rw [hE]
  have hgroup :
      ∑ E : Finset (Fin n), Q E.card * b (n - E.card) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ E ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun E => E.card = k),
          Q E.card * b (n - E.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (fun E _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using E.card_le_univ)))]
  rw [hgroup]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfilter :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun E => E.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext E; simp [Finset.mem_powersetCard]
  rw [hfilter]
  have hconst :
      ∑ E ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), Q E.card * b (n - E.card) =
      ∑ _E ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), Q k * b (n - k) := by
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [(Finset.mem_powersetCard.mp hE).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_assoc]

lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  by_cases hkn : k ≤ n
  · have h1 : n.choose k * k.factorial = n.descFactorial k :=
      (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    calc n.choose k ≤ n.choose k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
      _ = n.descFactorial k := h1
      _ ≤ n ^ k := Nat.descFactorial_le_pow n k
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    exact Nat.zero_le _

lemma Q_le_b_add_sum (n : ℕ) (hn : 1 ≤ n) :
    Q n ≤ b n + ∑ j ∈ Finset.Ico 1 n, min (n ^ (2 * (n - j))) (n ^ n) * b j := by
  unfold Q
  -- Canonical representative for a preorder r
  let cls : Rel n → Fin n → Finset (Fin n) :=
    fun r x => Finset.univ.filter (fun y => r x y = true ∧ r y x = true)
  let rep : Rel n → Fin n → Fin n := fun r x =>
    if h : (cls r x).Nonempty then (cls r x).min' h else x
  let reps : Rel n → Finset (Fin n) := fun r => Finset.univ.image (rep r)
  have hcls_self : ∀ r ∈ preorderSet n, ∀ x, x ∈ cls r x := by
    intro r hr x
    simp only [preorderSet, mem_filter, mem_univ, true_and] at hr
    simp [cls, hr.1 x]
  have hrep_mem : ∀ r ∈ preorderSet n, ∀ x, rep r x ∈ cls r x := by
    intro r hr x
    have hne : (cls r x).Nonempty := ⟨x, hcls_self r hr x⟩
    simp only [rep, dif_pos hne]
    exact Finset.min'_mem _ hne
  have hrep_equiv : ∀ r ∈ preorderSet n, ∀ x y,
      rep r x = rep r y ↔ (r x y = true ∧ r y x = true) := by
    intro r hr x y
    have hpre : IsPreorder r := by simpa [preorderSet] using hr
    constructor
    · intro heq
      have hx := hrep_mem r hr x
      have hy := hrep_mem r hr y
      simp only [cls, mem_filter, mem_univ, true_and] at hx hy
      rw [heq] at hx
      exact ⟨hpre.2 _ _ _ hx.1 hy.2, hpre.2 _ _ _ hy.1 hx.2⟩
    · intro ⟨hxy, hyx⟩
      have hclseq : cls r x = cls r y := by
        ext z
        simp only [cls, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨hxz, hzx⟩ => ⟨hpre.2 _ _ _ hyx hxz, hpre.2 _ _ _ hzx hxy⟩,
          fun ⟨hyz, hzy⟩ => ⟨hpre.2 _ _ _ hxy hyz, hpre.2 _ _ _ hzy hyx⟩⟩
      have hnex : (cls r x).Nonempty := ⟨x, hcls_self r hr x⟩
      have hney : (cls r y).Nonempty := ⟨y, hcls_self r hr y⟩
      simp only [rep, dif_pos hnex, dif_pos hney]
      congr 1
  have hrep_idemp : ∀ r ∈ preorderSet n, ∀ x, rep r (rep r x) = rep r x := by
    intro r hr x
    have hx := hrep_mem r hr x
    simp only [cls, mem_filter, mem_univ, true_and] at hx
    exact (hrep_equiv r hr (rep r x) x).mpr ⟨hx.2, hx.1⟩
  have hreps_card : ∀ r ∈ preorderSet n, (reps r).card ∈ Finset.Icc 1 n := by
    intro r _
    rw [Finset.mem_Icc]
    refine ⟨?_, by simpa using (reps r).card_le_univ⟩
    have hne : (reps r).Nonempty := ⟨rep r ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩
    exact Finset.card_pos.mpr hne
  rw [Finset.card_eq_sum_card_fiberwise (f := fun r => (reps r).card) (t := Finset.Icc 1 n) hreps_card]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext j; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
  · -- j = n: antisymmetric preorders -> at most b n
    rw [b_eq_card]
    refine card_le_card_of_inj (fun r x y => decide (x ≠ y) && r x y) ?_ ?_
    · intro r hr
      simp only [mem_filter] at hr
      have hpre := hr.1
      have hcard := hr.2
      have hreps_univ : reps r = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      have hrep_id : ∀ x, rep r x = x := by
        intro x
        have hx : x ∈ reps r := by rw [hreps_univ]; exact mem_univ x
        rcases mem_image.mp hx with ⟨y, _, rfl⟩
        exact hrep_idemp r hpre y
      simp only [preorderSet, mem_filter, mem_univ, true_and] at hpre
      simp only [strictSet, mem_filter, mem_univ, true_and, IsStrict]
      refine ⟨fun x => by simp, fun x y z hxy hyz => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy hyz ⊢
      refine ⟨?_, hpre.2 x y z hxy.2 hyz.2⟩
      rintro rfl
      have := (hrep_equiv r (by simp [preorderSet, hpre]) x y).mpr ⟨hxy.2, hyz.2⟩
      rw [hrep_id x, hrep_id y] at this
      exact hxy.1 this
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [mem_filter, preorderSet, mem_univ, true_and] at hr₁ hr₂
      funext x y
      by_cases hxy : x = y
      · subst hxy; rw [hr₁.1.1, hr₂.1.1]
      · have h := congr_fun (congr_fun heq x) y
        simpa [hxy] using h
  · -- 1 ≤ j < n
    rw [Finset.mem_Ico] at hj
    let idempSet : Finset (Fin n → Fin n) :=
      Finset.univ.filter (fun f => (∀ x, f (f x) = f x) ∧ (Finset.univ.image f).card = j)
    have hcard_prod :
        ((preorderSet n).filter (fun r => (reps r).card = j)).card ≤
        idempSet.card * b j := by
      rw [b_eq_card, ← Finset.card_product]
      refine card_le_card_of_inj
        (fun r =>
          if h : (reps r).card = j then
            let e : Fin j ≃ reps r := ((reps r).orderIsoOfFin h).toEquiv
            (rep r, fun a c => decide (a ≠ c) && r (e a).1 (e c).1)
          else (rep r, fun _ _ => false))
        ?_ ?_
      · intro r hr
        simp only [mem_filter] at hr
        rcases hr with ⟨hpre, hjr⟩
        simp only [dif_pos hjr, mem_product]
        refine ⟨?_, ?_⟩
        · simp only [idempSet, mem_filter, mem_univ, true_and]
          exact ⟨hrep_idemp r hpre, hjr⟩
        · let e : Fin j ≃ reps r := ((reps r).orderIsoOfFin hjr).toEquiv
          simp only [strictSet, mem_filter, mem_univ, true_and, IsStrict]
          have hpre' : IsPreorder r := by simpa [preorderSet] using hpre
          refine ⟨fun a => by simp, fun a c d hac hcd => ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hac hcd ⊢
          refine ⟨?_, hpre'.2 _ _ _ hac.2 hcd.2⟩
          rintro rfl
          have heqrep := (hrep_equiv r hpre (e a).1 (e c).1).mpr ⟨hac.2, hcd.2⟩
          have ha_id : rep r (e a).1 = (e a).1 := by
            rcases mem_image.mp (e a).2 with ⟨u, _, hu⟩
            rw [← hu]; exact hrep_idemp r hpre u
          have hc_id : rep r (e c).1 = (e c).1 := by
            rcases mem_image.mp (e c).2 with ⟨u, _, hu⟩
            rw [← hu]; exact hrep_idemp r hpre u
          rw [ha_id, hc_id] at heqrep
          exact hac.1 (e.injective (Subtype.ext heqrep))
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [mem_filter] at hr₁ hr₂
        rcases hr₁ with ⟨hpre₁, hj₁⟩
        rcases hr₂ with ⟨hpre₂, hj₂⟩
        simp only [dif_pos hj₁, dif_pos hj₂, Prod.mk.injEq] at heq
        rcases heq with ⟨hrep_eq, hs_eq⟩
        have hreps_eq : reps r₁ = reps r₂ := by simp [reps, hrep_eq]
        have hr_from_rep : ∀ r ∈ preorderSet n, ∀ x y,
            r x y = r (rep r x) (rep r y) := by
          intro r hpre x y
          have hpre' : IsPreorder r := by simpa [preorderSet] using hpre
          have hx := hrep_mem r hpre x
          have hy := hrep_mem r hpre y
          simp only [cls, mem_filter, mem_univ, true_and] at hx hy
          apply Bool.eq_iff_iff.mpr
          exact ⟨fun h => hpre'.2 _ _ _ hx.2 (hpre'.2 _ _ _ h hy.1),
            fun h => hpre'.2 _ _ _ hx.1 (hpre'.2 _ _ _ h hy.2)⟩
        funext x y
        rw [hr_from_rep r₁ hpre₁ x y, hr_from_rep r₂ hpre₂ x y]
        by_cases hxy : rep r₁ x = rep r₁ y
        · have hxy2 : rep r₂ x = rep r₂ y := by rwa [← hrep_eq]
          have hp₁ : IsPreorder r₁ := by simpa [preorderSet] using hpre₁
          have hp₂ : IsPreorder r₂ := by simpa [preorderSet] using hpre₂
          rw [hxy, hxy2, hp₁.1, hp₂.1]
        · let e₁ : Fin j ≃ reps r₁ := ((reps r₁).orderIsoOfFin hj₁).toEquiv
          let e₂ : Fin j ≃ reps r₂ := ((reps r₂).orderIsoOfFin hj₂).toEquiv
          have he_val : ∀ a : Fin j, (e₁ a).1 = (e₂ a).1 := by
            intro a
            have hgen : ∀ (S₁ S₂ : Finset (Fin n)) (h₁ : S₁.card = j) (h₂ : S₂.card = j),
                S₁ = S₂ → ((S₁.orderIsoOfFin h₁).toEquiv a).1 = ((S₂.orderIsoOfFin h₂).toEquiv a).1 := by
              rintro S₁ _ h₁ h₂ rfl; rfl
            exact hgen (reps r₁) (reps r₂) hj₁ hj₂ hreps_eq
          let ax : Fin j := e₁.symm ⟨rep r₁ x, mem_image_of_mem _ (mem_univ x)⟩
          let ay : Fin j := e₁.symm ⟨rep r₁ y, mem_image_of_mem _ (mem_univ y)⟩
          have hax1 : (e₁ ax).1 = rep r₁ x := by simp [ax]
          have hay1 : (e₁ ay).1 = rep r₁ y := by simp [ay]
          have hax2 : (e₂ ax).1 = rep r₂ x := by rw [← he_val, hax1, hrep_eq]
          have hay2 : (e₂ ay).1 = rep r₂ y := by rw [← he_val, hay1, hrep_eq]
          have hne : ax ≠ ay := by
            intro h; apply hxy; rw [← hax1, ← hay1, h]
          have h := congr_fun (congr_fun hs_eq ax) ay
          simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and] at h
          rw [← hax1, ← hay1, ← hax2, ← hay2]
          exact h
    refine hcard_prod.trans (Nat.mul_le_mul_right _ ?_)
    refine le_min ?_ ?_
    · -- idempSet.card ≤ n ^ (2 * (n - j))
      have hfib : idempSet.card =
          ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            (idempSet.filter (fun f => Finset.univ.image f = S)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun f => Finset.univ.image f)
          (t := Finset.powersetCard j Finset.univ)]
        intro f hf
        simp only [Finset.mem_coe, idempSet, mem_filter, mem_univ, true_and] at hf
        simp [Finset.mem_powersetCard, hf.2]
      rw [hfib]
      have hS : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          (idempSet.filter (fun f => Finset.univ.image f = S)).card ≤ j ^ (n - j) := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hSne with ⟨s₀, hs₀⟩
        have hSc : Sᶜ.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hS.2]
        have hcard_fun : (Finset.univ : Finset (↥(Sᶜ) → ↥S)).card = j ^ (n - j) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hS.2, hSc]
        rw [← hcard_fun]
        refine card_le_card_of_inj
          (fun f x =>
            if h : f x.1 ∈ S then ⟨f x.1, h⟩
            else ⟨s₀, hs₀⟩)
          (fun _ _ => mem_univ _) ?_
        intro f₁ hf₁ f₂ hf₂ heq
        simp only [mem_filter, idempSet, mem_univ, true_and] at hf₁ hf₂
        have hf₁_mem : ∀ x, f₁ x ∈ S := fun x => by
          rw [← hf₁.2]; exact mem_image_of_mem _ (mem_univ x)
        have hf₂_mem : ∀ x, f₂ x ∈ S := fun x => by
          rw [← hf₂.2]; exact mem_image_of_mem _ (mem_univ x)
        funext x
        by_cases hx : x ∈ S
        · have hx1 : x ∈ Finset.univ.image f₁ := by rwa [hf₁.2]
          have hx2 : x ∈ Finset.univ.image f₂ := by rwa [hf₂.2]
          rcases mem_image.mp hx1 with ⟨u₁, _, rfl⟩
          rcases mem_image.mp hx2 with ⟨u₂, _, hu₂⟩
          rw [hf₁.1.1 u₁, ← hu₂, hf₂.1.1 u₂]
        · have hx' : x ∈ Sᶜ := by simpa using hx
          have h := congr_fun heq ⟨x, hx'⟩
          simp only [dif_pos (hf₁_mem x), dif_pos (hf₂_mem x), Subtype.mk.injEq] at h
          exact h
      calc ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
              (idempSet.filter (fun f => Finset.univ.image f = S)).card
          ≤ ∑ _S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), j ^ (n - j) :=
            Finset.sum_le_sum hS
        _ = n.choose j * j ^ (n - j) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
        _ = n.choose (n - j) * j ^ (n - j) := by rw [Nat.choose_symm (le_of_lt hj.2)]
        _ ≤ n ^ (n - j) * n ^ (n - j) :=
            Nat.mul_le_mul (choose_le_pow_self n (n - j)) (Nat.pow_le_pow_left (le_of_lt hj.2) _)
        _ = n ^ (2 * (n - j)) := by rw [← pow_add, two_mul]
    · -- idempSet.card ≤ n ^ n
      calc idempSet.card ≤ (Finset.univ : Finset (Fin n → Fin n)).card := Finset.card_le_univ _
        _ = Fintype.card (Fin n → Fin n) := Finset.card_univ
        _ = n ^ n := by simp [Fintype.card_fin]

/-! ### Part 2: Trivial Bipartite Lower Bound `2 ^ (m ^ 2 / 4) ≤ b m` -/

lemma mul_half_eq_sq_div_four (m : ℕ) : (m / 2) * (m - m / 2) = m ^ 2 / 4 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k) ^ 2 = 4 * (k * k) := by ring
    have h3 : k + k - k = k := by omega
    rw [h1, h2, h3]
    exact (Nat.mul_div_right (k * k) (by norm_num)).symm
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    have h3 : 2 * k + 1 - k = k + 1 := by omega
    rw [h1, h2, h3]
    omega

lemma two_pow_sq_div_four_le_b (m : ℕ) : 2 ^ (m ^ 2 / 4) ≤ b m := by
  rw [b_eq_card, ← mul_half_eq_sq_div_four m]
  have hcard : (Finset.univ : Finset (Fin (m / 2) → Fin (m - m / 2) → Bool)).card =
      2 ^ ((m / 2) * (m - m / 2)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [← hcard]
  refine card_le_card_of_inj
    (fun E x y =>
      if hx : x.val < m / 2 then
        if hy : m / 2 ≤ y.val then E ⟨x.val, hx⟩ ⟨y.val - m / 2, by omega⟩ else false
      else false)
    ?_ ?_
  · intro E _
    simp only [strictSet, mem_filter, mem_univ, true_and, IsStrict]
    refine ⟨fun x => ?_, fun x y z hxy hyz => ?_⟩
    · by_cases hx : x.val < m / 2
      · have hnot : ¬ (m / 2 ≤ x.val) := by omega
        simp [hx, hnot]
      · simp [hx]
    · by_cases hx : x.val < m / 2
      · by_cases hy : m / 2 ≤ y.val
        · have hy' : ¬ (y.val < m / 2) := by omega
          simp [hy'] at hyz
        · simp [hx, hy] at hxy
      · simp [hx] at hxy
  · intro E₁ _ E₂ _ heq
    funext i j
    have hi : i.val < m := by omega
    have hj : m / 2 + j.val < m := by omega
    have h := congr_fun (congr_fun heq ⟨i.val, hi⟩) ⟨m / 2 + j.val, hj⟩
    have h1 : i.val < m / 2 := i.2
    have h2 : m / 2 ≤ m / 2 + j.val := by omega
    have h3 : (⟨m / 2 + j.val - m / 2, by omega⟩ : Fin (m - m / 2)) = j := by
      ext; dsimp; omega
    simp only [dif_pos h1, dif_pos h2, h3] at h
    exact h

/-! ### Part 3: Galvin's Proof of Dilworth's Theorem & Counting Narrow Posets -/

def IsAntichain {α : Type*} (r : α → α → Bool) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r x y = false

def IsChain {α : Type*} (r : α → α → Bool) (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r x y = true ∨ r y x = true

lemma IsAntichain.subset {α : Type*} {r : α → α → Bool} {A B : Finset α}
    (hB : IsAntichain r B) (hAB : A ⊆ B) : IsAntichain r A :=
  fun x hx y hy hne => hB x (hAB hx) y (hAB hy) hne

lemma IsChain.subset {α : Type*} {r : α → α → Bool} {A B : Finset α}
    (hB : IsChain r B) (hAB : A ⊆ B) : IsChain r A :=
  fun x hx y hy hne => hB x (hAB hx) y (hAB hy) hne

lemma exists_maximal {α : Type*} {r : α → α → Bool} (hr : IsStrict r) :
    ∀ U : Finset α, U.Nonempty → ∃ a ∈ U, ∀ y ∈ U, r a y = false := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | @insert x s hxs ih =>
    intro _
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨m, hm, hmax⟩
      by_cases hmx : r m x = true
      · refine ⟨x, mem_insert_self _ _, fun y hy => ?_⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact hr.1 _
        · cases hxy : r x y
          · rfl
          · exfalso
            have := hr.2 m x y hmx hxy
            rw [hmax y hy] at this
            exact Bool.false_ne_true this
      · refine ⟨m, mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact Bool.eq_false_iff.mpr hmx
        · exact hmax y hy
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, mem_singleton_self x, fun y hy => by rw [mem_singleton.mp hy, hr.1]⟩

lemma exists_chain_max {α : Type*} {r : α → α → Bool} (hr : IsStrict r)
    {C : Finset α} (hC : IsChain r C) (hne : C.Nonempty) :
    ∃ m ∈ C, ∀ y ∈ C, y = m ∨ r y m = true := by
  rcases exists_maximal hr C hne with ⟨m, hm, hmax⟩
  refine ⟨m, hm, fun y hy => ?_⟩
  by_cases hym : y = m
  · exact Or.inl hym
  · rcases hC y hy m hm hym with h | h
    · exact Or.inr h
    · rw [hmax y hy] at h; exact absurd h Bool.false_ne_true

theorem dilworth {α : Type*} {r : α → α → Bool} (hr : IsStrict r) :
    ∀ (n : ℕ) (U : Finset α), U.card = n →
    ∀ w : ℕ, (∀ A : Finset α, A ⊆ U → IsAntichain r A → A.card ≤ w) →
    ∃ C : Fin w → Finset α, (∀ i, IsChain r (C i)) ∧ (∀ x ∈ U, ∃ i, x ∈ C i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hUcard w hw
    by_cases hUne : U.Nonempty
    · rcases exists_maximal hr U hUne with ⟨a, haU, hamax⟩
      let U' : Finset α := U.erase a
      have hU'lt : U'.card < n := by
        rw [← hUcard]; exact Finset.card_erase_lt_of_mem haU
      let 𝒜 : Finset (Finset α) := U'.powerset.filter (IsAntichain r)
      have h𝒜ne : 𝒜.Nonempty := ⟨∅, by simp [𝒜, IsAntichain]⟩
      let k : ℕ := (𝒜.image Finset.card).max' (h𝒜ne.image _)
      have hk_max : ∀ A : Finset α, A ⊆ U' → IsAntichain r A → A.card ≤ k := by
        intro A hAU' hA
        exact Finset.le_max' _ _ (mem_image_of_mem _ (by simp [𝒜, hAU', hA]))
      have hk_ex : ∃ A₀ ∈ 𝒜, A₀.card = k := by
        have hmem := Finset.max'_mem (𝒜.image Finset.card) (h𝒜ne.image _)
        rcases mem_image.mp hmem with ⟨A₀, hA₀, hcard⟩
        exact ⟨A₀, hA₀, hcard⟩
      have hk_le_w : k ≤ w := by
        rcases hk_ex with ⟨A₀, hA₀, hA₀c⟩
        rw [← hA₀c]
        simp only [𝒜, mem_filter, mem_powerset] at hA₀
        exact hw A₀ (hA₀.1.trans (Finset.erase_subset a U)) hA₀.2
      -- Apply IH to U' with width k
      rcases ih U'.card hU'lt U' rfl k hk_max with ⟨C₀, hC₀_chain, hC₀_cov⟩
      -- Make chains pairwise disjoint and contained in U'
      let C : Fin k → Finset α := fun i =>
        ((C₀ i) ∩ U').filter (fun x => ∀ j : Fin k, j < i → x ∉ C₀ j)
      have hC_sub : ∀ i, C i ⊆ U' := fun i x hx => (mem_inter.mp (mem_filter.mp hx).1).2
      have hC_chain : ∀ i, IsChain r (C i) := fun i =>
        (hC₀_chain i).subset (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).1)
      have hC_disj : ∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact (mem_filter.mp hxj).2 i hlt (mem_inter.mp (mem_filter.mp hxi).1).1
        · exact (mem_filter.mp hxi).2 j hgt (mem_inter.mp (mem_filter.mp hxj).1).1
      have hC_cov : ∀ x ∈ U', ∃ i : Fin k, x ∈ C i := by
        intro x hx
        have hex : ∃ m : ℕ, ∃ hm : m < k, x ∈ C₀ ⟨m, hm⟩ := by
          rcases hC₀_cov x hx with ⟨i, hi⟩
          exact ⟨i.val, i.isLt, hi⟩
        let m := Nat.find hex
        rcases Nat.find_spec hex with ⟨hm, hxm⟩
        refine ⟨⟨m, hm⟩, mem_filter.mpr ⟨mem_inter.mpr ⟨hxm, hx⟩, fun j hji hxj => ?_⟩⟩
        exact Nat.find_min hex hji ⟨j.isLt, hxj⟩
      -- Every k-antichain in U' meets every C i
      have hmeet : ∀ A ∈ 𝒜, A.card = k → ∀ i : Fin k, ∃ y ∈ A, y ∈ C i := by
        intro A hA hAcard i
        simp only [𝒜, mem_filter, mem_powerset] at hA
        let idx : α → Fin k := fun x =>
          if h : x ∈ U' then Classical.choose (hC_cov x h)
          else i
        have hidx_mem : ∀ x ∈ A, x ∈ C (idx x) := by
          intro x hx
          have hxU' : x ∈ U' := hA.1 hx
          simp only [idx, dif_pos hxU']
          exact Classical.choose_spec (hC_cov x hxU')
        have hidx_inj : Set.InjOn idx (A : Set α) := by
          intro x hx y hy hxy
          by_contra hne
          have hxC := hidx_mem x hx
          have hyC := hidx_mem y hy
          rw [hxy] at hxC
          rcases hC_chain (idx y) x hxC y hyC hne with h | h
          · rw [hA.2 x hx y hy hne] at h; exact Bool.false_ne_true h
          · rw [hA.2 y hy x hx (Ne.symm hne)] at h; exact Bool.false_ne_true h
        have hcard_img : (A.image idx).card = k := by
          rw [Finset.card_image_of_injOn hidx_inj, hAcard]
        have himg_univ : A.image idx = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard_img)
        have hi_mem : i ∈ A.image idx := by rw [himg_univ]; exact mem_univ i
        rcases mem_image.mp hi_mem with ⟨y, hyA, hyi⟩
        exact ⟨y, hyA, by rw [← hyi]; exact hidx_mem y hyA⟩
      -- For each i, pick maximum x_i in C i belonging to some k-antichain of U'
      let S : Fin k → Finset α := fun i =>
        (C i).filter (fun x => ∃ A ∈ 𝒜, A.card = k ∧ x ∈ A)
      have hS_ne : ∀ i : Fin k, (S i).Nonempty := by
        intro i
        rcases hk_ex with ⟨A₀, hA₀, hA₀c⟩
        rcases hmeet A₀ hA₀ hA₀c i with ⟨y, hyA, hyC⟩
        exact ⟨y, mem_filter.mpr ⟨hyC, A₀, hA₀, hA₀c, hyA⟩⟩
      have hS_max : ∀ i : Fin k, ∃ x ∈ S i, ∀ y ∈ S i, y = x ∨ r y x = true := fun i =>
        exists_chain_max hr ((hC_chain i).subset (Finset.filter_subset _ _)) (hS_ne i)
      let x : Fin k → α := fun i => Classical.choose (hS_max i)
      have hx_mem : ∀ i, x i ∈ S i := fun i => (Classical.choose_spec (hS_max i)).1
      have hx_max : ∀ i, ∀ y ∈ S i, y = x i ∨ r y (x i) = true :=
        fun i => (Classical.choose_spec (hS_max i)).2
      have hx_in_C : ∀ i, x i ∈ C i := fun i => (mem_filter.mp (hx_mem i)).1
      have hx_inj : Function.Injective x := by
        intro i j hij
        by_contra hne
        exact Finset.disjoint_left.mp (hC_disj i j hne) (hx_in_C i) (hij ▸ hx_in_C j)
      have hx_anti : ∀ i j : Fin k, i ≠ j → r (x i) (x j) = false := by
        intro i j hij
        rcases (mem_filter.mp (hx_mem j)).2 with ⟨Aj, hAj, hAjc, hxjAj⟩
        rcases hmeet Aj hAj hAjc i with ⟨y, hyAj, hyCi⟩
        have hySi : y ∈ S i := mem_filter.mpr ⟨hyCi, Aj, hAj, hAjc, hyAj⟩
        have hy_ne_xj : y ≠ x j := by
          intro heq
          exact Finset.disjoint_left.mp (hC_disj i j hij) hyCi (heq ▸ hx_in_C j)
        have hAj_anti : IsAntichain r Aj := (mem_filter.mp hAj).2
        cases h : r (x i) (x j)
        · rfl
        · exfalso
          rcases hx_max i y hySi with heq | hry
          · rw [← heq] at h
            rw [hAj_anti y hyAj (x j) hxjAj hy_ne_xj] at h
            exact Bool.false_ne_true h
          · have htrans := hr.2 y (x i) (x j) hry h
            rw [hAj_anti y hyAj (x j) hxjAj hy_ne_xj] at htrans
            exact Bool.false_ne_true htrans
      -- Split into Case A (a incomparable to all x i) vs Case B (∃ i₀, r (x i₀) a = true)
      by_cases hcase : ∀ i : Fin k, r (x i) a = false
      · -- Case A: insert a {x i} is a (k + 1)-antichain in U, so k + 1 ≤ w
        let X : Finset α := insert a (Finset.univ.image x)
        have ha_not_img : a ∉ Finset.univ.image x := by
          intro h
          rcases mem_image.mp h with ⟨i, _, hi⟩
          have hxU' : x i ∈ U' := hC_sub i (hx_in_C i)
          rw [hi] at hxU'
          exact (Finset.mem_erase.mp hxU').1 rfl
        have hX_sub : X ⊆ U := by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · exact haU
          · rcases mem_image.mp hu with ⟨i, _, rfl⟩
            exact Finset.erase_subset a U (hC_sub i (hx_in_C i))
        have hX_anti : IsAntichain r X := by
          intro u hu v hv huv
          rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
          · exact absurd rfl huv
          · exact hamax v (hX_sub (mem_insert_of_mem hv))
          · rcases mem_image.mp hu with ⟨i, _, rfl⟩
            exact hcase i
          · rcases mem_image.mp hu with ⟨i, _, rfl⟩
            rcases mem_image.mp hv with ⟨j, _, rfl⟩
            exact hx_anti i j (fun h => huv (congrArg x h))
        have hX_card : X.card = k + 1 := by
          rw [Finset.card_insert_of_notMem ha_not_img, Finset.card_image_of_injective _ hx_inj,
            Finset.card_univ, Fintype.card_fin]
        have hk1_le_w : k + 1 ≤ w := hX_card ▸ hw X hX_sub hX_anti
        refine ⟨fun i =>
          if h1 : i.val < k then C ⟨i.val, h1⟩
          else if i.val = k then {a}
          else ∅, ?_, ?_⟩
        · intro i
          dsimp only
          split_ifs with h1 h2
          · exact hC_chain ⟨i.val, h1⟩
          · intro u hu v hv huv
            rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv
            exact absurd rfl huv
          · intro u hu; exact absurd hu (notMem_empty u)
        · intro u hu
          by_cases hua : u = a
          · subst hua
            refine ⟨⟨k, by omega⟩, ?_⟩
            simp
          · rcases hC_cov u (Finset.mem_erase.mpr ⟨hua, hu⟩) with ⟨j, hj⟩
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            simpa [j.isLt] using hj
      · -- Case B: ∃ i₀, r (x i₀) a = true
        push Not at hcase
        rcases hcase with ⟨i₀, hi₀⟩
        have hi₀_true : r (x i₀) a = true := Bool.eq_true_of_not_eq_false hi₀
        let Cstar : Finset α :=
          insert a ((C i₀).filter (fun y => y = x i₀ ∨ r y (x i₀) = true))
        have hCstar_chain : IsChain r Cstar := by
          intro u hu v hv huv
          rcases mem_insert.mp hu with hu_eq | hu <;> rcases mem_insert.mp hv with hv_eq | hv
          · exact absurd (hu_eq.trans hv_eq.symm) huv
          · rw [hu_eq]
            rcases (mem_filter.mp hv).2 with hvx | hvy
            · rw [hvx]; exact Or.inr hi₀_true
            · exact Or.inr (hr.2 v (x i₀) a hvy hi₀_true)
          · rw [hv_eq]
            rcases (mem_filter.mp hu).2 with hux | huy
            · rw [hux]; exact Or.inl hi₀_true
            · exact Or.inl (hr.2 u (x i₀) a huy hi₀_true)
          · exact hC_chain i₀ u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv
        let U'' : Finset α := U \ Cstar
        have hU''_sub_U' : U'' ⊆ U' := by
          intro u hu
          rcases mem_sdiff.mp hu with ⟨huU, huC⟩
          exact Finset.mem_erase.mpr ⟨fun h => huC (h ▸ mem_insert_self a _), huU⟩
        have hU''_lt : U''.card < n :=
          lt_of_le_of_lt (Finset.card_le_card hU''_sub_U') hU'lt
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ i₀))
        have hU''_width : ∀ A : Finset α, A ⊆ U'' → IsAntichain r A → A.card ≤ k - 1 := by
          intro A hAU'' hA
          have hAU' : A ⊆ U' := hAU''.trans hU''_sub_U'
          have hAle : A.card ≤ k := hk_max A hAU' hA
          by_contra hgt
          have hAeq : A.card = k := by omega
          have hA_mem : A ∈ 𝒜 := by simp [𝒜, hAU', hA]
          rcases hmeet A hA_mem hAeq i₀ with ⟨y, hyA, hyCi₀⟩
          have hySi₀ : y ∈ S i₀ := mem_filter.mpr ⟨hyCi₀, A, hA_mem, hAeq, hyA⟩
          have hyCstar : y ∈ Cstar :=
            mem_insert_of_mem (mem_filter.mpr ⟨hyCi₀, hx_max i₀ y hySi₀⟩)
          exact (mem_sdiff.mp (hAU'' hyA)).2 hyCstar
        rcases ih U''.card hU''_lt U'' rfl (k - 1) hU''_width with ⟨E, hE_chain, hE_cov⟩
        refine ⟨fun i =>
          if h1 : i.val < k - 1 then E ⟨i.val, h1⟩
          else if i.val = k - 1 then Cstar
          else ∅, ?_, ?_⟩
        · intro i
          dsimp only
          split_ifs with h1 h2
          · exact hE_chain ⟨i.val, h1⟩
          · exact hCstar_chain
          · intro u hu; exact absurd hu (notMem_empty u)
        · intro u hu
          by_cases huC : u ∈ Cstar
          · refine ⟨⟨k - 1, by omega⟩, ?_⟩
            simp [huC]
          · rcases hE_cov u (mem_sdiff.mpr ⟨hu, huC⟩) with ⟨j, hj⟩
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            simpa [j.isLt] using hj
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      exact ⟨fun _ => ∅, fun _ u hu => absurd hu (notMem_empty u),
        fun u hu => absurd hu (notMem_empty u)⟩

noncomputable def narrowSet (m w : ℕ) : Finset (Rel m) :=
  (strictSet m).filter (fun r => ∀ A : Finset (Fin m), IsAntichain r A → A.card ≤ w)

noncomputable def wideSet (m w : ℕ) : Finset (Rel m) :=
  (strictSet m).filter (fun r => ¬ (∀ A : Finset (Fin m), IsAntichain r A → A.card ≤ w))

noncomputable def narrowCount (m w : ℕ) : ℕ := (narrowSet m w).card
noncomputable def wideCount (m w : ℕ) : ℕ := (wideSet m w).card

lemma narrowCount_add_wideCount (m w : ℕ) : narrowCount m w + wideCount m w = b m := by
  rw [b_eq_card, narrowCount, wideCount, narrowSet, wideSet]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1
  ext r; simp only [mem_union, mem_filter]; tauto

lemma narrowCount_le (m w : ℕ) (hw : w ≤ m + 1) :
    narrowCount m w ≤ (m + 1) ^ (m * (w + 2)) := by
  unfold narrowCount
  by_cases hm : m = 0
  · subst hm
    calc (narrowSet 0 w).card ≤ b 0 := by
          rw [b_eq_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
      _ = 1 := b_zero
      _ = (0 + 1) ^ (0 * (w + 2)) := by simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  by_cases hw0 : w = 0
  · subst hw0
    have hempty : narrowSet m 0 = ∅ := by
      ext r
      simp only [narrowSet, mem_filter, notMem_empty, iff_false, not_and, not_forall]
      intro hr
      refine ⟨{⟨0, hm_pos⟩}, fun x hx y hy hne => ?_, by simp⟩
      rw [mem_singleton.mp hx, mem_singleton.mp hy] at hne
      exact absurd rfl hne
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
  -- Target encoding type: (chainOf, rank, cut)
  let T := (Fin m → Fin w) × (Fin m → Fin m) × (Fin m → Fin w → Fin (m + 1))
  have hT_card : (Finset.univ : Finset T).card = w ^ m * m ^ m * (m + 1) ^ (m * w) := by
    rw [Finset.card_univ]
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, mul_comm w m]
    ring
  have hchain_ex : ∀ r ∈ narrowSet m w,
      ∃ ch : Fin m → Fin w, ∀ j : Fin w, IsChain r (Finset.univ.filter (fun y => ch y = j)) := by
    intro r hr
    simp only [narrowSet, strictSet, mem_filter, mem_univ, true_and] at hr
    rcases dilworth hr.1 m Finset.univ (by simp) w (fun A _ hA => hr.2 A hA) with ⟨C, hC_chain, hC_cov⟩
    refine ⟨fun x => Classical.choose (hC_cov x (mem_univ x)), fun j => ?_⟩
    refine (hC_chain j).subset (fun y hy => ?_)
    have hj : Classical.choose (hC_cov y (mem_univ y)) = j := (mem_filter.mp hy).2
    rw [← hj]
    exact Classical.choose_spec (hC_cov y (mem_univ y))
  let encode : Rel m → T := fun r =>
    if h : r ∈ narrowSet m w then
      let ch := Classical.choose (hchain_ex r h)
      let rk : Fin m → Fin m := fun y =>
        ⟨(Finset.univ.filter (fun z => ch z = ch y ∧ r z y = true)).card, by
          have hr : IsStrict r := by
            simp only [narrowSet, strictSet, mem_filter, mem_univ, true_and] at h
            exact h.1
          have hsub : Finset.univ.filter (fun z => ch z = ch y ∧ r z y = true) ⊂ Finset.univ := by
            rw [Finset.ssubset_univ_iff]
            intro heq
            have hy : y ∈ Finset.univ.filter (fun z => ch z = ch y ∧ r z y = true) := by
              rw [heq]; exact mem_univ y
            have := (mem_filter.mp hy).2.2
            rw [hr.1 y] at this
            exact Bool.false_ne_true this
          simpa using Finset.card_lt_card hsub⟩
      let ct : Fin m → Fin w → Fin (m + 1) := fun x j =>
        ⟨(Finset.univ.filter (fun y => ch y = j ∧ r y x = true)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
      (ch, rk, ct)
    else (fun _ => ⟨0, hw_pos⟩, fun _ => ⟨0, hm_pos⟩, fun _ _ => ⟨0, Nat.zero_lt_succ m⟩)
  have hrec : ∀ r (hr : r ∈ narrowSet m w), ∀ y x : Fin m,
      r y x = decide (((encode r).2.1 y).val < ((encode r).2.2 x ((encode r).1 y)).val) := by
    intro r hr y x
    have hrS : IsStrict r := by
      simp only [narrowSet, strictSet, mem_filter, mem_univ, true_and] at hr
      exact hr.1
    have hch_chain := Classical.choose_spec (hchain_ex r hr)
    simp only [encode, dif_pos hr]
    set ch := Classical.choose (hchain_ex r hr)
    let B := Finset.univ.filter (fun z => ch z = ch y ∧ r z y = true)
    let A := Finset.univ.filter (fun z => ch z = ch y ∧ r z x = true)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hryx
      have hss : B ⊂ A := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => ?_⟩
        · simp only [B, A, mem_filter, mem_univ, true_and] at hz ⊢
          exact ⟨hz.1, hrS.2 z y x hz.2 hryx⟩
        · have hyA : y ∈ A := by simp [A, hryx]
          rw [← heq] at hyA
          have := (mem_filter.mp hyA).2.2
          rw [hrS.1 y] at this
          exact Bool.false_ne_true this
      exact Finset.card_lt_card hss
    · intro hlt
      by_contra hryx_ne
      have hryx : r y x = false := Bool.eq_false_iff.mpr hryx_ne
      have hsub : A ⊆ B := by
        intro z hz
        simp only [A, B, mem_filter, mem_univ, true_and] at hz ⊢
        refine ⟨hz.1, ?_⟩
        have hzy_ne : z ≠ y := by
          rintro rfl; rw [hryx] at hz; exact Bool.false_ne_true hz.2
        have hzC : z ∈ Finset.univ.filter (fun u => ch u = ch y) := by simp [hz.1]
        have hyC : y ∈ Finset.univ.filter (fun u => ch u = ch y) := by simp
        rcases hch_chain (ch y) z hzC y hyC hzy_ne with hzy | hyz
        · exact hzy
        · exfalso
          have := hrS.2 y z x hyz hz.2
          rw [hryx] at this
          exact Bool.false_ne_true this
      exact Nat.not_lt_of_ge (Finset.card_le_card hsub) hlt
  have hle : (narrowSet m w).card ≤ (Finset.univ : Finset T).card := by
    refine card_le_card_of_inj encode (fun _ _ => mem_univ _) ?_
    intro r₁ hr₁ r₂ hr₂ heq
    funext y x
    rw [hrec r₁ hr₁ y x, hrec r₂ hr₂ y x, heq]
  calc (narrowSet m w).card ≤ w ^ m * m ^ m * (m + 1) ^ (m * w) := hT_card ▸ hle
    _ ≤ (m + 1) ^ m * (m + 1) ^ m * (m + 1) ^ (m * w) := by
        gcongr
        exact Nat.le_succ m
    _ = (m + 1) ^ (m * (w + 2)) := by
        rw [← pow_add, ← pow_add]
        congr 1; ring

/-! ### Part 4: One-Step Extension, Asymptotic Growth of `L`, and Ratio Bounds -/

lemma exists_antichain_equiv {m w : ℕ} {r : Rel m} (hr : r ∈ wideSet m w) :
    ∃ A : Finset (Fin m), IsAntichain r A ∧ A.card = w + 1 := by
  simp only [wideSet, mem_filter] at hr
  have hnot := hr.2
  push Not at hnot
  rcases hnot with ⟨A, hA, hcard⟩
  rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard) with ⟨A', hA'sub, hA'card⟩
  exact ⟨A', hA.subset hA'sub, hA'card⟩

lemma one_step_extension (m w : ℕ) : 2 ^ (w + 1) * wideCount m w ≤ b (m + 1) := by
  rw [b_eq_card, wideCount]
  have hcard :
      (wideSet m w ×ˢ (Finset.univ : Finset (Fin (w + 1) → Bool))).card =
      2 ^ (w + 1) * (wideSet m w).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, mul_comm]
  rw [← hcard]
  let pickA : ∀ r, r ∈ wideSet m w → Finset (Fin m) :=
    fun r hr => Classical.choose (exists_antichain_equiv hr)
  let pickE : ∀ r (hr : r ∈ wideSet m w), Fin (w + 1) ≃ pickA r hr :=
    fun r hr => ((pickA r hr).orderIsoOfFin (Classical.choose_spec (exists_antichain_equiv hr)).2).toEquiv
  let extRel : Rel m × (Fin (w + 1) → Bool) → Rel (m + 1) := fun p =>
    if h : p.1 ∈ wideSet m w then
      let e := pickE p.1 h
      let D : Fin m → Bool := fun x =>
        decide (∃ i : Fin (w + 1), p.2 i = true ∧ (x = (e i).1 ∨ p.1 x (e i).1 = true))
      fun x y =>
        if hx : x.val < m then
          if hy : y.val < m then p.1 ⟨x.val, hx⟩ ⟨y.val, hy⟩
          else D ⟨x.val, hx⟩
        else false
    else fun _ _ => false
  refine card_le_card_of_inj extRel ?_ ?_
  · intro p hp
    rcases p with ⟨r, f⟩
    rw [Finset.mem_product] at hp
    have hrw : r ∈ wideSet m w := hp.1
    have hrS : IsStrict r := by
      simp only [wideSet, strictSet, mem_filter, mem_univ, true_and] at hrw
      exact hrw.1
    simp only [strictSet, mem_filter, mem_univ, true_and, IsStrict, extRel, dif_pos hrw]
    refine ⟨fun x => ?_, fun x y z hxy hyz => ?_⟩
    · by_cases hx : x.val < m
      · simp [hx, hrS.1]
      · simp [hx]
    · by_cases hx : x.val < m
      · by_cases hy : y.val < m
        · by_cases hz : z.val < m
          · simp only [dif_pos hx, dif_pos hy, dif_pos hz] at hxy hyz ⊢
            exact hrS.2 _ _ _ hxy hyz
          · simp only [dif_pos hx, dif_pos hy, dif_neg hz, decide_eq_true_eq] at hxy hyz ⊢
            rcases hyz with ⟨i, hfi, hye | hrye⟩
            · exact ⟨i, hfi, Or.inr (hye ▸ hxy)⟩
            · exact ⟨i, hfi, Or.inr (hrS.2 _ _ _ hxy hrye)⟩
        · simp [hy] at hyz
      · simp [hx] at hxy
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨r₁, f₁⟩
    rcases p₂ with ⟨r₂, f₂⟩
    rw [Finset.mem_product] at hp₁ hp₂
    have hr₁ : r₁ ∈ wideSet m w := hp₁.1
    have hr₂ : r₂ ∈ wideSet m w := hp₂.1
    have hr_eq : r₁ = r₂ := by
      funext x y
      have h := congr_fun (congr_fun heq ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
      simp only [extRel, dif_pos hr₁, dif_pos hr₂, dif_pos x.isLt, dif_pos y.isLt] at h
      exact h
    subst hr_eq
    congr 1
    have hrS : IsStrict r₁ := by
      simp only [wideSet, strictSet, mem_filter, mem_univ, true_and] at hr₁
      exact hr₁.1
    have hA_anti : IsAntichain r₁ (pickA r₁ hr₁) :=
      (Classical.choose_spec (exists_antichain_equiv hr₁)).1
    let e := pickE r₁ hr₁
    funext i
    have h := congr_fun (congr_fun heq ⟨(e i).1.val, Nat.lt_succ_of_lt (e i).1.isLt⟩)
      ⟨m, Nat.lt_succ_self m⟩
    have hm_not : ¬ (m < m) := Nat.lt_irrefl m
    simp only [extRel, dif_pos hr₁, dif_pos (e i).1.isLt, dif_neg hm_not] at h
    have hrec : ∀ f : Fin (w + 1) → Bool,
        decide (∃ j : Fin (w + 1), f j = true ∧
          ((e i).1 = (e j).1 ∨ r₁ (e i).1 (e j).1 = true)) = f i := by
      intro f
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨j, hfj, hij | hrij⟩
        · have : i = j := e.injective (Subtype.ext hij)
          rwa [this]
        · exfalso
          by_cases heij : (e i).1 = (e j).1
          · rw [heij, hrS.1] at hrij; exact Bool.false_ne_true hrij
          · rw [hA_anti (e i).1 (e i).2 (e j).1 (e j).2 heij] at hrij
            exact Bool.false_ne_true hrij
      · intro hfi
        exact ⟨i, hfi, Or.inl rfl⟩
    have h1 := hrec f₁
    have h2 := hrec f₂
    rw [← h1, ← h2]
    exact h

def L (n : ℕ) : ℕ := Nat.log 2 n + 3

lemma L_ge_three (n : ℕ) : 3 ≤ L n := Nat.le_add_left 3 _

lemma L_pos (n : ℕ) : (0 : ℝ) < (L n : ℝ) := by
  have : 3 ≤ L n := L_ge_three n
  positivity

lemma L_mono {a b : ℕ} (h : a ≤ b) : L a ≤ L b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 3

lemma succ_le_two_pow_L (n : ℕ) : n + 1 ≤ 2 ^ (L n) := by
  unfold L
  have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    by_cases hn : n = 0
    · subst hn; norm_num
    · exact Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma two_pow_L_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ (L n) ≤ 8 * n := by
  unfold L
  have h := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn)
  calc 2 ^ (Nat.log 2 n + 3) = 2 ^ (Nat.log 2 n) * 8 := by rw [pow_add]; norm_num
    _ ≤ n * 8 := Nat.mul_le_mul_right 8 h
    _ = 8 * n := mul_comm n 8

lemma two_rpow_neg_L_le (n : ℕ) : (2 : ℝ) ^ (-(L n : ℝ)) ≤ ((n : ℝ) + 1)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have h1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (L n) := by
    exact_mod_cast succ_le_two_pow_L n
  exact inv_anti₀ (by positivity) h1

lemma eventually_L_pow_le (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * (L n : ℝ) ^ 5 ≤ (n : ℝ) := by
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ 5 / (2 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1 : ℝ) < 2)
  have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * C')))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M, hM⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (Nat.ceil (C' * (M : ℝ) ^ 5)), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : C' * (M : ℝ) ^ 5 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  by_cases hLM : M ≤ L n
  · have hlt := hM (L n) hLM
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L n) := by positivity
    have hmul : (L n : ℝ) ^ 5 * (8 * C') ≤ (2 : ℝ) ^ (L n) := by
      have h1 : (L n : ℝ) ^ 5 / (2 : ℝ) ^ (L n) ≤ 1 / (8 * C') := le_of_lt hlt
      rw [div_le_div_iff₀ hpow_pos (by positivity)] at h1
      linarith
    have h2L : (2 : ℝ) ^ (L n) ≤ 8 * (n : ℝ) := by exact_mod_cast two_pow_L_le n hn1
    have hC_le : C ≤ C' := le_max_left C 1
    have hL5_nn : 0 ≤ (L n : ℝ) ^ 5 := by positivity
    calc C * (L n : ℝ) ^ 5 ≤ C' * (L n : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hC_le hL5_nn
      _ ≤ (2 : ℝ) ^ (L n) / 8 := by linarith
      _ ≤ (8 * (n : ℝ)) / 8 := by linarith
      _ = (n : ℝ) := by ring
  · have hLlt : (L n : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt (Nat.lt_of_not_ge hLM)
    have hC_le : C ≤ C' := le_max_left C 1
    have hL5_le : (L n : ℝ) ^ 5 ≤ (M : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hLlt 5
    calc C * (L n : ℝ) ^ 5 ≤ C' * (L n : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ ≤ C' * (M : ℝ) ^ 5 := mul_le_mul_of_nonneg_left hL5_le (le_of_lt hC')
      _ ≤ (n : ℝ) := hn2

lemma narrowCount_le_two_rpow (m w k : ℕ) (hw : w ≤ m + 1) (hm : m ≤ k) :
    (narrowCount m w : ℝ) ≤ (2 : ℝ) ^ ((L k : ℝ) * (m : ℝ) * ((w : ℝ) + 2)) := by
  have h1 : narrowCount m w ≤ (m + 1) ^ (m * (w + 2)) := narrowCount_le m w hw
  have h2 : m + 1 ≤ 2 ^ (L k) :=
    (Nat.add_le_add_right hm 1).trans (succ_le_two_pow_L k)
  have h3 : narrowCount m w ≤ (2 ^ (L k)) ^ (m * (w + 2)) :=
    h1.trans (Nat.pow_le_pow_left h2 _)
  rw [← pow_mul] at h3
  have h4 : (narrowCount m w : ℝ) ≤ ((2 ^ (L k * (m * (w + 2))) : ℕ) : ℝ) := by exact_mod_cast h3
  calc (narrowCount m w : ℝ) ≤ ((2 ^ (L k * (m * (w + 2))) : ℕ) : ℝ) := h4
    _ = (2 : ℝ) ^ ((L k * (m * (w + 2)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((L k : ℝ) * (m : ℝ) * ((w : ℝ) + 2)) := by
        congr 1; push_cast; ring

lemma two_rpow_le_b (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4 - 1) ≤ (b m : ℝ) := by
  have hnat : 2 ^ (m ^ 2 / 4) ≤ b m := two_pow_sq_div_four_le_b m
  have hexp : (m : ℝ) ^ 2 / 4 - 1 ≤ ((m ^ 2 / 4 : ℕ) : ℝ) := by
    have hdiv : m ^ 2 < 4 * (m ^ 2 / 4 + 1) := Nat.lt_mul_div_succ (m ^ 2) (by norm_num)
    have hdivR : (m : ℝ) ^ 2 < 4 * (((m ^ 2 / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
    linarith
  calc (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4 - 1) ≤ (2 : ℝ) ^ ((m ^ 2 / 4 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ (m ^ 2 / 4) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (b m : ℝ) := by exact_mod_cast hnat

lemma div_nat_cast_le (a d : ℕ) (hd : 0 < d) : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  have : (a / d) * d ≤ a := Nat.div_mul_le_self a d
  exact_mod_cast this

lemma div_le_succ_div_nat_cast (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (((a / d + 1 : ℕ) : ℝ)) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have : a ≤ (a / d + 1) * d := by
    have h := Nat.lt_mul_div_succ a hd
    nlinarith
  exact_mod_cast this

lemma one_step_ratio :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      (b m : ℝ) / (b (m + 1) : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / (20 * (L m : ℝ))) := by
  have hev := eventually_L_pow_le 100
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 10, fun m hm => ?_⟩
  have hmM : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm10 : 10 ≤ m := le_trans (le_max_right _ _) hm
  have hL5 : 100 * (L m : ℝ) ^ 5 ≤ (m : ℝ) := hM₀ m hmM
  have hL3 : (3 : ℝ) ≤ (L m : ℝ) := by exact_mod_cast L_ge_three m
  have hLpos : (0 : ℝ) < (L m : ℝ) := by linarith
  have hL1 : 100 * (L m : ℝ) ≤ (m : ℝ) := by
    have : (L m : ℝ) ^ 1 ≤ (L m : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at this
    linarith
  let w : ℕ := m / (12 * L m)
  have hd_pos : 0 < 12 * L m := by have := L_ge_three m; omega
  have hw_le : w ≤ m + 1 := (Nat.div_le_self m _).trans (Nat.le_succ m)
  have hbm1_pos : (0 : ℝ) < (b (m + 1) : ℝ) := by exact_mod_cast b_pos (m + 1)
  have hsplit : (b m : ℝ) = (narrowCount m w : ℝ) + (wideCount m w : ℝ) := by
    exact_mod_cast (narrowCount_add_wideCount m w).symm
  have hext : (2 : ℝ) ^ (w + 1) * (wideCount m w : ℝ) ≤ (b (m + 1) : ℝ) := by
    exact_mod_cast one_step_extension m w
  have hwide_div : (wideCount m w : ℝ) / (b (m + 1) : ℝ) ≤ (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_le_iff₀ hbm1_pos]
    calc (wideCount m w : ℝ) = ((2 : ℝ) ^ (w + 1))⁻¹ * ((2 : ℝ) ^ (w + 1) * (wideCount m w : ℝ)) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ (w + 1))⁻¹ * (b (m + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hext (by positivity)
  have hw1_ge : (m : ℝ) / (12 * (L m : ℝ)) ≤ ((w + 1 : ℕ) : ℝ) := by
    have := div_le_succ_div_nat_cast m (12 * L m) hd_pos
    push_cast at this ⊢
    exact this
  have hterm1 : (wideCount m w : ℝ) / (b (m + 1) : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℝ) / (12 * (L m : ℝ))) := by
    refine hwide_div.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    rw [neg_div]
    exact neg_le_neg hw1_ge
  have hw_ub : (w : ℝ) ≤ (m : ℝ) / (12 * (L m : ℝ)) := by
    have := div_nat_cast_le m (12 * L m) hd_pos
    push_cast at this
    exact this
  have hnarrow : (narrowCount m w : ℝ) ≤ (2 : ℝ) ^ ((L m : ℝ) * (m : ℝ) * ((w : ℝ) + 2)) :=
    narrowCount_le_two_rpow m w m hw_le (le_refl m)
  have hbm1_lb : (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4 - 1) ≤ (b (m + 1) : ℝ) := by
    have h1 := two_rpow_le_b (m + 1)
    have h2 : (m : ℝ) ^ 2 / 4 - 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / 4 - 1 := by
      push_cast; nlinarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans h1
  have hterm2 : (narrowCount m w : ℝ) / (b (m + 1) : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℝ) / (12 * (L m : ℝ))) := by
    calc (narrowCount m w : ℝ) / (b (m + 1) : ℝ)
        ≤ (2 : ℝ) ^ ((L m : ℝ) * (m : ℝ) * ((w : ℝ) + 2)) / (2 : ℝ) ^ ((m : ℝ) ^ 2 / 4 - 1) :=
          div_le_div₀ (by positivity) hnarrow (by positivity) hbm1_lb
      _ = (2 : ℝ) ^ ((L m : ℝ) * (m : ℝ) * ((w : ℝ) + 2) - ((m : ℝ) ^ 2 / 4 - 1)) := by
          rw [← Real.rpow_sub (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(m : ℝ) / (12 * (L m : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hLmw : (L m : ℝ) * (m : ℝ) * (w : ℝ) ≤ (m : ℝ) ^ 2 / 12 := by
            have hmul := mul_le_mul_of_nonneg_left hw_ub (by positivity : 0 ≤ (L m : ℝ) * (m : ℝ))
            have heq : (L m : ℝ) * (m : ℝ) * ((m : ℝ) / (12 * (L m : ℝ))) = (m : ℝ) ^ 2 / 12 := by
              field_simp
            linarith
          have hneg : -(m : ℝ) ≤ -(m : ℝ) / (12 * (L m : ℝ)) := by
            rw [neg_div]
            refine neg_le_neg ?_
            exact div_le_self (by positivity) (by linarith)
          have hmR : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
          nlinarith
  calc (b m : ℝ) / (b (m + 1) : ℝ)
      = (narrowCount m w : ℝ) / (b (m + 1) : ℝ) + (wideCount m w : ℝ) / (b (m + 1) : ℝ) := by
        rw [hsplit, add_div]
    _ ≤ (2 : ℝ) ^ (-(m : ℝ) / (12 * (L m : ℝ))) + (2 : ℝ) ^ (-(m : ℝ) / (12 * (L m : ℝ))) :=
        add_le_add hterm2 hterm1
    _ = (2 : ℝ) ^ ((1 : ℝ) + -(m : ℝ) / (12 * (L m : ℝ))) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, two_mul]
    _ ≤ (2 : ℝ) ^ (-(m : ℝ) / (20 * (L m : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hpos : (0 : ℝ) < 12 * (L m : ℝ) := by linarith
        have hpos2 : (0 : ℝ) < 20 * (L m : ℝ) := by linarith
        rw [neg_div, neg_div]
        have hdiff : (m : ℝ) / (12 * (L m : ℝ)) - (m : ℝ) / (20 * (L m : ℝ)) =
            (m : ℝ) / (30 * (L m : ℝ)) := by
          field_simp; ring
        have hge1 : (1 : ℝ) ≤ (m : ℝ) / (30 * (L m : ℝ)) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        linarith

lemma iterated_ratio :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ j, n / 3 ≤ j → j ≤ n →
      (b j : ℝ) / (b n : ℝ) ≤ (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
  rcases one_step_ratio with ⟨M₀, hM₀⟩
  refine ⟨max (3 * M₀) 12, fun n hn j hj1 hj2 => ?_⟩
  have hnM : 3 * M₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn12 : 12 ≤ n := le_trans (le_max_right _ _) hn
  have hstep : ∀ t : ℕ, j + t ≤ n →
      (b j : ℝ) / (b (j + t) : ℝ) ≤ (2 : ℝ) ^ (-(t : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hpos : (0 : ℝ) < (b j : ℝ) := by exact_mod_cast b_pos j
      simp [div_self (ne_of_gt hpos)]
    | succ t ih =>
      intro hle
      have hlt : j + t ≤ n := Nat.le_of_succ_le hle
      have hIH := ih hlt
      have hmM : M₀ ≤ j + t := by omega
      have hratio := hM₀ (j + t) hmM
      have hLle : (L (j + t) : ℝ) ≤ (L n : ℝ) := by exact_mod_cast L_mono hlt
      have hm_ge : (n : ℝ) / 4 ≤ ((j + t : ℕ) : ℝ) := by
        have h4 : n ≤ 4 * (n / 3) := by omega
        have h4' : n ≤ 4 * (j + t) := by omega
        have h4R : (n : ℝ) ≤ 4 * ((j + t : ℕ) : ℝ) := by exact_mod_cast h4'
        linarith
      have hexp : -((j + t : ℕ) : ℝ) / (20 * (L (j + t) : ℝ)) ≤ -(n : ℝ) / (80 * (L n : ℝ)) := by
        rw [neg_div, neg_div]
        refine neg_le_neg ?_
        have hL1 : (0 : ℝ) < (L (j + t) : ℝ) := L_pos (j + t)
        have hL2 : (0 : ℝ) < (L n : ℝ) := L_pos n
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hratio' : (b (j + t) : ℝ) / (b (j + t + 1) : ℝ) ≤
          (2 : ℝ) ^ (-(n : ℝ) / (80 * (L n : ℝ))) :=
        hratio.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      have hpos_mid : (0 : ℝ) < (b (j + t) : ℝ) := by exact_mod_cast b_pos (j + t)
      have hmul_eq : (b j : ℝ) / (b (j + (t + 1)) : ℝ) =
          ((b j : ℝ) / (b (j + t) : ℝ)) * ((b (j + t) : ℝ) / (b (j + t + 1) : ℝ)) := by
        have : j + (t + 1) = j + t + 1 := by omega
        rw [this]
        field_simp [ne_of_gt hpos_mid]
      rw [hmul_eq]
      calc ((b j : ℝ) / (b (j + t) : ℝ)) * ((b (j + t) : ℝ) / (b (j + t + 1) : ℝ))
          ≤ (2 : ℝ) ^ (-(t : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) *
            (2 : ℝ) ^ (-(n : ℝ) / (80 * (L n : ℝ))) :=
            mul_le_mul hIH hratio' (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-(t : ℝ) * (n : ℝ) / (80 * (L n : ℝ)) + -(n : ℝ) / (80 * (L n : ℝ))) := by
            rw [← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
            congr 1; push_cast; ring
  have h := hstep (n - j) (by omega)
  rwa [Nat.add_sub_of_le hj2] at h

/-! ### Part 5: `Q n / b n → 1` and Constant Bound `Q k ≤ C₀ * b k` -/

lemma tendsto_inv_add_one : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp h

lemma Q_div_b_tendsto_one : Tendsto (fun n : ℕ => (Q n : ℝ) / (b n : ℝ)) atTop (nhds 1) := by
  rcases iterated_ratio with ⟨N₁, hN₁⟩
  have hev := eventually_L_pow_le 1000
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₂, hN₂⟩
  have hupper : ∀ᶠ n : ℕ in atTop,
      (Q n : ℝ) / (b n : ℝ) ≤ 1 + 2 * ((n : ℝ) + 1)⁻¹ := by
    rw [Filter.eventually_atTop]
    refine ⟨max (max N₁ N₂) 12, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn12 : 12 ≤ n := le_trans (le_max_right _ _) hn
    have hL5 : 1000 * (L n : ℝ) ^ 5 ≤ (n : ℝ) := hN₂ n hn2
    have hL3 : (3 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast L_ge_three n
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hL2 : 1000 * (L n : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hL1 : 1000 * (L n : ℝ) ≤ (n : ℝ) := by
      have : (L n : ℝ) ^ 1 ≤ (L n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [pow_one] at this
      linarith
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast b_pos n
    have hQ : (Q n : ℝ) ≤ (b n : ℝ) +
        ∑ j ∈ Finset.Ico 1 n, (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * (b j : ℝ) := by
      have h := Q_le_b_add_sum n (by omega)
      have hR : (Q n : ℝ) ≤ ((b n + ∑ j ∈ Finset.Ico 1 n,
          min (n ^ (2 * (n - j))) (n ^ n) * b j : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hR
      simpa using hR
    have hQdiv : (Q n : ℝ) / (b n : ℝ) ≤ 1 +
        (∑ j ∈ Finset.Ico 1 n, (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ))) := by
      rw [div_le_iff₀ hbn_pos]
      calc (Q n : ℝ) ≤ (b n : ℝ) +
            ∑ j ∈ Finset.Ico 1 n, (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * (b j : ℝ) := hQ
        _ = (1 + ∑ j ∈ Finset.Ico 1 n,
              (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ))) * (b n : ℝ) := by
            rw [add_mul, one_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [ne_of_gt hbn_pos]
    have hsplit : Finset.Ico 1 n = Finset.Ico 1 (n / 3) ∪ Finset.Ico (n / 3) n := by
      ext j; simp only [mem_Ico, mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 (n / 3)) (Finset.Ico (n / 3) n) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj] at hQdiv
    have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ (L n : ℝ) := by
      rw [Real.rpow_natCast]
      have : n ≤ 2 ^ (L n) := (Nat.le_succ n).trans (succ_le_two_pow_L n)
      exact_mod_cast this
    -- Sum 1: j < n / 3
    have hsum1 : ∑ j ∈ Finset.Ico 1 (n / 3),
        (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ)) ≤
        ((n : ℝ) + 1)⁻¹ := by
      have hterm : ∀ j ∈ Finset.Ico 1 (n / 3),
          (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ)) ≤
          (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ) + (n : ℝ) ^ 2 / 9 - ((n : ℝ) ^ 2 / 4 - 1)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hmin : (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ)) := by
          calc (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) ≤ (n : ℝ) ^ n := by
                exact_mod_cast min_le_right _ _
            _ ≤ ((2 : ℝ) ^ (L n)) ^ n := by
                gcongr
                have : n ≤ 2 ^ (L n) := (Nat.le_succ n).trans (succ_le_two_pow_L n)
                exact_mod_cast this
            _ = (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ)) := by
                rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
        have hbj : (b j : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 9) := by
          have h1 : (b j : ℝ) ≤ (2 : ℝ) ^ ((j ^ 2 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast b_le_two_pow_sq j
          refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          have h3j : 3 * j ≤ n := by omega
          have h3jR : 3 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3j
          push_cast; nlinarith
        have hbn : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) ≤ (b n : ℝ) := two_rpow_le_b n
        calc (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ))
            ≤ (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ)) *
              ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 9) / (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1)) := by
              refine mul_le_mul hmin (div_le_div₀ (by positivity) hbj (by positivity) hbn)
                (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ) + (n : ℝ) ^ 2 / 9 - ((n : ℝ) ^ 2 / 4 - 1)) := by
              rw [← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
      calc ∑ j ∈ Finset.Ico 1 (n / 3),
              (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ))
          ≤ ∑ _j ∈ Finset.Ico 1 (n / 3),
              (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ) + (n : ℝ) ^ 2 / 9 - ((n : ℝ) ^ 2 / 4 - 1)) :=
            Finset.sum_le_sum hterm
        _ ≤ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ) + (n : ℝ) ^ 2 / 9 - ((n : ℝ) ^ 2 / 4 - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (Finset.Ico 1 (n / 3)).card ≤ n := by rw [Nat.card_Ico]; omega
            exact_mod_cast this
        _ ≤ (2 : ℝ) ^ (L n : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * (L n : ℝ) + (n : ℝ) ^ 2 / 9 - ((n : ℝ) ^ 2 / 4 - 1)) :=
            mul_le_mul_of_nonneg_right hn_le_2L (by positivity)
        _ = (2 : ℝ) ^ ((L n : ℝ) + ((n : ℝ) * (L n : ℝ) + (n : ℝ) ^ 2 / 9 - ((n : ℝ) ^ 2 / 4 - 1))) := by
            rw [← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-(L n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hnR : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
            nlinarith
        _ ≤ ((n : ℝ) + 1)⁻¹ := two_rpow_neg_L_le n
    -- Sum 2: n / 3 ≤ j < n
    have hsum2 : ∑ j ∈ Finset.Ico (n / 3) n,
        (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ)) ≤
        ((n : ℝ) + 1)⁻¹ := by
      have hterm : ∀ j ∈ Finset.Ico (n / 3) n,
          (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ)) ≤
          (2 : ℝ) ^ (2 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ))) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hr_ge1 : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
          have : 1 ≤ n - j := by omega
          exact_mod_cast this
        have hmin : (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) ≤
            (2 : ℝ) ^ (2 * ((n - j : ℕ) : ℝ) * (L n : ℝ)) := by
          calc (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) ≤ (n : ℝ) ^ (2 * (n - j)) := by
                exact_mod_cast min_le_left _ _
            _ ≤ ((2 : ℝ) ^ (L n)) ^ (2 * (n - j)) := by
                gcongr
                have : n ≤ 2 ^ (L n) := (Nat.le_succ n).trans (succ_le_two_pow_L n)
                exact_mod_cast this
            _ = (2 : ℝ) ^ (2 * ((n - j : ℕ) : ℝ) * (L n : ℝ)) := by
                rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
        have hrat := hN₁ n hn1 j hj.1 (le_of_lt hj.2)
        calc (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ))
            ≤ (2 : ℝ) ^ (2 * ((n - j : ℕ) : ℝ) * (L n : ℝ)) *
              (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) :=
              mul_le_mul hmin hrat (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (((n - j : ℕ) : ℝ) * (2 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ)))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (2 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hneg : 2 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ)) ≤ 0 := by
                rw [sub_nonpos, le_div_iff₀ (by positivity)]
                linarith
              nlinarith
      calc ∑ j ∈ Finset.Ico (n / 3) n,
              (min (n ^ (2 * (n - j))) (n ^ n) : ℝ) * ((b j : ℝ) / (b n : ℝ))
          ≤ ∑ _j ∈ Finset.Ico (n / 3) n,
              (2 : ℝ) ^ (2 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ))) :=
            Finset.sum_le_sum hterm
        _ ≤ (n : ℝ) * (2 : ℝ) ^ (2 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (Finset.Ico (n / 3) n).card ≤ n := by rw [Nat.card_Ico]; omega
            exact_mod_cast this
        _ ≤ (2 : ℝ) ^ (L n : ℝ) * (2 : ℝ) ^ (2 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ))) :=
            mul_le_mul_of_nonneg_right hn_le_2L (by positivity)
        _ = (2 : ℝ) ^ (3 * (L n : ℝ) - (n : ℝ) / (80 * (L n : ℝ))) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(L n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h4 : 4 * (L n : ℝ) ≤ (n : ℝ) / (80 * (L n : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]
              linarith
            linarith
        _ ≤ ((n : ℝ) + 1)⁻¹ := two_rpow_neg_L_le n
    linarith
  have hlower : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (Q n : ℝ) / (b n : ℝ) := by
    refine Filter.Eventually.of_forall fun n => ?_
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast b_pos n
    rw [one_le_div hbn_pos]
    exact_mod_cast b_le_Q n
  have hlim_up : Tendsto (fun n : ℕ => (1 : ℝ) + 2 * ((n : ℝ) + 1)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_add_one.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlower hupper

lemma exists_Q_le_const_mul_b : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k : ℕ, (Q k : ℝ) ≤ C₀ * (b k : ℝ) := by
  have hev := Q_div_b_tendsto_one.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let C₀ : ℝ := 2 + ∑ k ∈ Finset.range N, (Q k : ℝ) / (b k : ℝ)
  have hC₀_nn : 0 ≤ C₀ := by
    refine add_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
  refine ⟨C₀, hC₀_nn, fun k => ?_⟩
  have hbk_pos : (0 : ℝ) < (b k : ℝ) := by exact_mod_cast b_pos k
  rw [← div_le_iff₀ hbk_pos]
  by_cases hk : k < N
  · have hle : (Q k : ℝ) / (b k : ℝ) ≤ ∑ j ∈ Finset.range N, (Q j : ℝ) / (b j : ℝ) :=
      Finset.single_le_sum (f := fun j => (Q j : ℝ) / (b j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr hk)
    linarith
  · have hlt := hN k (Nat.le_of_not_lt hk)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, (Q j : ℝ) / (b j : ℝ) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith

/-! ### Part 6: Two-Poset Antichain Extension & Middle Terms → 0 -/

lemma two_poset_extension (k l w₁ w₂ : ℕ) :
    2 ^ ((w₁ + 1) * (w₂ + 1)) * wideCount k w₁ * wideCount l w₂ ≤ b (k + l) := by
  rw [b_eq_card, wideCount, wideCount]
  let EType := Fin (w₁ + 1) → Fin (w₂ + 1) → Bool
  have hcard :
      ((wideSet k w₁ ×ˢ wideSet l w₂) ×ˢ (Finset.univ : Finset EType)).card =
      2 ^ ((w₁ + 1) * (w₂ + 1)) * (wideSet k w₁).card * (wideSet l w₂).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    ring
  rw [← hcard]
  let pickA₁ : ∀ r, r ∈ wideSet k w₁ → Finset (Fin k) :=
    fun r hr => Classical.choose (exists_antichain_equiv hr)
  let pickE₁ : ∀ r (hr : r ∈ wideSet k w₁), Fin (w₁ + 1) ≃ pickA₁ r hr :=
    fun r hr => ((pickA₁ r hr).orderIsoOfFin (Classical.choose_spec (exists_antichain_equiv hr)).2).toEquiv
  let pickA₂ : ∀ r, r ∈ wideSet l w₂ → Finset (Fin l) :=
    fun r hr => Classical.choose (exists_antichain_equiv hr)
  let pickE₂ : ∀ r (hr : r ∈ wideSet l w₂), Fin (w₂ + 1) ≃ pickA₂ r hr :=
    fun r hr => ((pickA₂ r hr).orderIsoOfFin (Classical.choose_spec (exists_antichain_equiv hr)).2).toEquiv
  let buildSum : (Rel k × Rel l) × EType → (Fin k ⊕ Fin l) → (Fin k ⊕ Fin l) → Bool := fun p =>
    if h : p.1.1 ∈ wideSet k w₁ ∧ p.1.2 ∈ wideSet l w₂ then
      let e₁ := pickE₁ p.1.1 h.1
      let e₂ := pickE₂ p.1.2 h.2
      fun u v =>
        match u, v with
        | Sum.inl x₁, Sum.inl x₂ => p.1.1 x₁ x₂
        | Sum.inr y₁, Sum.inr y₂ => p.1.2 y₁ y₂
        | Sum.inr _, Sum.inl _ => false
        | Sum.inl x, Sum.inr y =>
            decide (∃ i : Fin (w₁ + 1), ∃ j : Fin (w₂ + 1),
              (x = (e₁ i).1 ∨ p.1.1 x (e₁ i).1 = true) ∧
              p.2 i j = true ∧
              ((e₂ j).1 = y ∨ p.1.2 (e₂ j).1 y = true))
    else fun _ _ => false
  let extRel : (Rel k × Rel l) × EType → Rel (k + l) := fun p u v =>
    buildSum p (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
  refine card_le_card_of_inj extRel ?_ ?_
  · intro p hp
    rcases p with ⟨⟨r₁, r₂⟩, E⟩
    simp only [mem_product, mem_univ, and_true] at hp
    have hr₁S : IsStrict r₁ := by
      simp only [wideSet, strictSet, mem_filter, mem_univ, true_and] at hp
      exact hp.1.1
    have hr₂S : IsStrict r₂ := by
      simp only [wideSet, strictSet, mem_filter, mem_univ, true_and] at hp
      exact hp.2.1
    simp only [strictSet, mem_filter, mem_univ, true_and, IsStrict, extRel]
    refine ⟨fun u => ?_, fun u v z huv hvz => ?_⟩
    · simp only [buildSum, dif_pos hp]
      cases finSumFinEquiv.symm u with
      | inl x => exact hr₁S.1 x
      | inr y => exact hr₂S.1 y
    · simp only [buildSum, dif_pos hp] at huv hvz ⊢
      cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hu, hv, hz] at huv hvz ⊢
      · exact hr₁S.2 _ _ _ huv hvz
      · rcases hvz with ⟨i, hx | hrx, j, hE, hy⟩
        · exact ⟨i, Or.inr (hx ▸ huv), j, hE, hy⟩
        · exact ⟨i, Or.inr (hr₁S.2 _ _ _ huv hrx), j, hE, hy⟩
      · rcases huv with ⟨i, hx, j, hE, hy | hry⟩
        · exact ⟨i, hx, j, hE, Or.inr (hy ▸ hvz)⟩
        · exact ⟨i, hx, j, hE, Or.inr (hr₂S.2 _ _ _ hry hvz)⟩
      · exact hr₂S.2 _ _ _ huv hvz
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨⟨r₁, r₂⟩, E₁⟩
    rcases p₂ with ⟨⟨r₁', r₂'⟩, E₂⟩
    simp only [mem_product, mem_univ, and_true] at hp₁ hp₂
    have hsum_eq : ∀ a b, buildSum ((r₁, r₂), E₁) a b = buildSum ((r₁', r₂'), E₂) a b := by
      intro a b
      have h := congr_fun (congr_fun heq (finSumFinEquiv a)) (finSumFinEquiv b)
      simpa [extRel] using h
    have hr₁_eq : r₁ = r₁' := by
      funext x₁ x₂
      have h := hsum_eq (Sum.inl x₁) (Sum.inl x₂)
      simpa [buildSum, dif_pos hp₁, dif_pos hp₂] using h
    have hr₂_eq : r₂ = r₂' := by
      funext y₁ y₂
      have h := hsum_eq (Sum.inr y₁) (Sum.inr y₂)
      simpa [buildSum, dif_pos hp₁, dif_pos hp₂] using h
    subst hr₁_eq hr₂_eq
    congr 1
    have hr₁S : IsStrict r₁ := by
      simp only [wideSet, strictSet, mem_filter, mem_univ, true_and] at hp₁; exact hp₁.1.1
    have hr₂S : IsStrict r₂ := by
      simp only [wideSet, strictSet, mem_filter, mem_univ, true_and] at hp₁; exact hp₁.2.1
    have hA₁ : IsAntichain r₁ (pickA₁ r₁ hp₁.1) :=
      (Classical.choose_spec (exists_antichain_equiv hp₁.1)).1
    have hA₂ : IsAntichain r₂ (pickA₂ r₂ hp₁.2) :=
      (Classical.choose_spec (exists_antichain_equiv hp₁.2)).1
    let e₁ := pickE₁ r₁ hp₁.1
    let e₂ := pickE₂ r₂ hp₁.2
    funext i j
    have h := hsum_eq (Sum.inl (e₁ i).1) (Sum.inr (e₂ j).1)
    simp only [buildSum, dif_pos hp₁] at h
    have hrec : ∀ E : EType,
        decide (∃ i' : Fin (w₁ + 1), ∃ j' : Fin (w₂ + 1),
          ((e₁ i).1 = (e₁ i').1 ∨ r₁ (e₁ i).1 (e₁ i').1 = true) ∧
          E i' j' = true ∧
          ((e₂ j').1 = (e₂ j).1 ∨ r₂ (e₂ j').1 (e₂ j).1 = true)) = E i j := by
      intro E
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i', j', hi, hE, hj⟩
        have hii : i = i' := by
          rcases hi with hi | hi
          · exact e₁.injective (Subtype.ext hi)
          · exfalso
            by_cases he : (e₁ i).1 = (e₁ i').1
            · rw [he, hr₁S.1] at hi; exact Bool.false_ne_true hi
            · rw [hA₁ (e₁ i).1 (e₁ i).2 (e₁ i').1 (e₁ i').2 he] at hi
              exact Bool.false_ne_true hi
        have hjj : j' = j := by
          rcases hj with hj | hj
          · exact e₂.injective (Subtype.ext hj)
          · exfalso
            by_cases he : (e₂ j').1 = (e₂ j).1
            · rw [he, hr₂S.1] at hj; exact Bool.false_ne_true hj
            · rw [hA₂ (e₂ j').1 (e₂ j').2 (e₂ j).1 (e₂ j).2 he] at hj
              exact Bool.false_ne_true hj
        rwa [hii, ← hjj]
      · intro hE
        exact ⟨i, j, Or.inl rfl, hE, Or.inl rfl⟩
    have h1 := hrec E₁
    have h2 := hrec E₂
    rw [← h1, ← h2]
    exact h

lemma middle_term_subcaseB {n k : ℕ} (hn12 : 12 ≤ n)
    (hL5 : 1000000000 * (L n : ℝ) ^ 5 ≤ (n : ℝ))
    (hrat_fn : ∀ j, n / 3 ≤ j → j ≤ n →
      (b j : ℝ) / (b n : ℝ) ≤ (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (n : ℝ) / (80 * (L n : ℝ))))
    (hk1 : 1 ≤ k) (hkhalf : k ≤ n / 2) (hkK : n / (160 * L n) < k) :
    (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ) / (b n : ℝ) ≤
    3 * (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
  have hL3 : (3 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast L_ge_three n
  have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
  have hL3_le : 1000000000 * (L n : ℝ) ^ 3 ≤ (n : ℝ) := by
    have : (L n : ℝ) ^ 3 ≤ (L n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hL2_le : 1000000000 * (L n : ℝ) ^ 2 ≤ (n : ℝ) := by
    have : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hL1_le : 1000000000 * (L n : ℝ) ≤ (n : ℝ) := by
    have : (L n : ℝ) ^ 1 ≤ (L n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at this
    linarith
  let l : ℕ := n - k
  have hkl : k + l = n := Nat.add_sub_of_le (by omega)
  have hbn_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast b_pos n
  have hk_lb : (n : ℝ) / (160 * (L n : ℝ)) ≤ (k : ℝ) := by
    have h1 : n / (160 * L n) + 1 ≤ k := hkK
    have h2 := div_le_succ_div_nat_cast n (160 * L n) (by have := L_ge_three n; omega)
    have h3 : ((n / (160 * L n) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    push_cast at h2 h3 ⊢
    exact h2.trans h3
  have hl_lb : (n : ℝ) / 2 ≤ (l : ℝ) := by
    have : n ≤ 2 * l := by omega
    have hR : (n : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast this
    linarith
  have hk_ub : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have : 2 * k ≤ n := by omega
    have hR : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hl_ub : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  let d : ℕ := 1000 * (L n) ^ 2
  have hd_pos : 0 < d := by have := L_ge_three n; positivity
  let w₁ : ℕ := k / d
  let w₂ : ℕ := l / d
  have hw₁_le : w₁ ≤ k + 1 := (Nat.div_le_self k d).trans (Nat.le_succ k)
  have hw₂_le : w₂ ≤ l + 1 := (Nat.div_le_self l d).trans (Nat.le_succ l)
  have hch_2n : (n.choose k : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.choose_le_two_pow n k
  have hprod_split :
      (b k : ℝ) * (b l : ℝ) ≤
      (wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ) +
      (narrowCount k w₁ : ℝ) * (b l : ℝ) +
      (b k : ℝ) * (narrowCount l w₂ : ℝ) := by
    have hk_eq : (b k : ℝ) = (narrowCount k w₁ : ℝ) + (wideCount k w₁ : ℝ) := by
      exact_mod_cast (narrowCount_add_wideCount k w₁).symm
    have hl_eq : (b l : ℝ) = (narrowCount l w₂ : ℝ) + (wideCount l w₂ : ℝ) := by
      exact_mod_cast (narrowCount_add_wideCount l w₂).symm
    rw [hk_eq, hl_eq]
    have hnn : 0 ≤ (narrowCount k w₁ : ℝ) * (narrowCount l w₂ : ℝ) := by positivity
    linarith
  have htwo : (2 : ℝ) ^ ((w₁ + 1) * (w₂ + 1)) * (wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ) ≤
      (b n : ℝ) := by
    have := two_poset_extension k l w₁ w₂
    rw [hkl] at this
    exact_mod_cast this
  have hwide_both :
      (wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ) / (b n : ℝ) ≤
      (2 : ℝ) ^ (-(((w₁ + 1) * (w₂ + 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_le_iff₀ hbn_pos]
    calc (wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ)
        = ((2 : ℝ) ^ ((w₁ + 1) * (w₂ + 1)))⁻¹ *
          ((2 : ℝ) ^ ((w₁ + 1) * (w₂ + 1)) * (wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ)) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ ((w₁ + 1) * (w₂ + 1)))⁻¹ * (b n : ℝ) :=
          mul_le_mul_of_nonneg_left htwo (by positivity)
  -- Term B1
  have hB1 : (2 : ℝ) ^ (n : ℝ) * ((wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ) / (b n : ℝ)) ≤
      (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
    calc (2 : ℝ) ^ (n : ℝ) * ((wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ) / (b n : ℝ))
        ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(((w₁ + 1) * (w₂ + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hwide_both (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) - (((w₁ + 1) * (w₂ + 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hw1_lb : (k : ℝ) / (1000 * (L n : ℝ) ^ 2) ≤ ((w₁ + 1 : ℕ) : ℝ) := by
            have := div_le_succ_div_nat_cast k d hd_pos
            push_cast [d] at this ⊢
            exact this
          have hw2_lb : (l : ℝ) / (1000 * (L n : ℝ) ^ 2) ≤ ((w₂ + 1 : ℕ) : ℝ) := by
            have := div_le_succ_div_nat_cast l d hd_pos
            push_cast [d] at this ⊢
            exact this
          have hw1_lb' : (n : ℝ) / (160000 * (L n : ℝ) ^ 3) ≤ ((w₁ + 1 : ℕ) : ℝ) := by
            refine le_trans ?_ hw1_lb
            have : (n : ℝ) / (160000 * (L n : ℝ) ^ 3) =
                ((n : ℝ) / (160 * (L n : ℝ))) / (1000 * (L n : ℝ) ^ 2) := by
              field_simp; ring
            rw [this]
            exact div_le_div_of_nonneg_right hk_lb (by positivity)
          have hw2_lb' : (n : ℝ) / (2000 * (L n : ℝ) ^ 2) ≤ ((w₂ + 1 : ℕ) : ℝ) := by
            refine le_trans ?_ hw2_lb
            have : (n : ℝ) / (2000 * (L n : ℝ) ^ 2) =
                ((n : ℝ) / 2) / (1000 * (L n : ℝ) ^ 2) := by
              field_simp; ring
            rw [this]
            exact div_le_div_of_nonneg_right hl_lb (by positivity)
          have hprod_lb : (n : ℝ) ^ 2 / (320000000 * (L n : ℝ) ^ 5) ≤
              (((w₁ + 1) * (w₂ + 1) : ℕ) : ℝ) := by
            have hmul := mul_le_mul hw1_lb' hw2_lb' (by positivity) (by positivity)
            have heq : (n : ℝ) / (160000 * (L n : ℝ) ^ 3) *
                ((n : ℝ) / (2000 * (L n : ℝ) ^ 2)) =
                (n : ℝ) ^ 2 / (320000000 * (L n : ℝ) ^ 5) := by
              field_simp; ring
            rw [heq] at hmul
            push_cast at hmul ⊢
            exact hmul
          have hge : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 / (320000000 * (L n : ℝ) ^ 5) := by
            rw [le_div_iff₀ (by positivity)]
            have h1 : 640000000 * (L n : ℝ) ^ 5 ≤ (n : ℝ) := by
              have hnn : (0 : ℝ) ≤ (L n : ℝ) ^ 5 := by positivity
              linarith only [hL5, hnn]
            have heq : 2 * (n : ℝ) * (320000000 * (L n : ℝ) ^ 5) =
                (n : ℝ) * (640000000 * (L n : ℝ) ^ 5) := by ring
            rw [heq, sq]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith only [hprod_lb, hge, hL1_le, hLpos]
  -- Term B2
  have hB2 : (2 : ℝ) ^ (n : ℝ) * ((narrowCount k w₁ : ℝ) * (b l : ℝ) / (b n : ℝ)) ≤
      (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
    have hnar : (narrowCount k w₁ : ℝ) ≤ (2 : ℝ) ^ ((L n : ℝ) * (k : ℝ) * ((w₁ : ℝ) + 2)) :=
      narrowCount_le_two_rpow k w₁ n hw₁_le (by omega)
    have hrat : (b l : ℝ) / (b n : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
      have h := hrat_fn l (by omega) (Nat.sub_le n k)
      rwa [Nat.sub_sub_self (by omega)] at h
    have hw1_ub : (w₁ : ℝ) ≤ (k : ℝ) / (1000 * (L n : ℝ) ^ 2) := by
      have := div_nat_cast_le k d hd_pos
      push_cast [d] at this
      exact this
    have hnar_exp : (L n : ℝ) * (k : ℝ) * ((w₁ : ℝ) + 2) ≤
        (k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ)) + 2 * (k : ℝ) * (L n : ℝ) := by
      have h1 : (L n : ℝ) * (k : ℝ) * (w₁ : ℝ) ≤ (k : ℝ) ^ 2 / (1000 * (L n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hw1_ub (by positivity : (0 : ℝ) ≤ (L n : ℝ) * (k : ℝ))
        have heq : (L n : ℝ) * (k : ℝ) * ((k : ℝ) / (1000 * (L n : ℝ) ^ 2)) =
            (k : ℝ) ^ 2 / (1000 * (L n : ℝ)) := by
          field_simp
        linarith only [hmul, heq]
      have h2 : (k : ℝ) ^ 2 / (1000 * (L n : ℝ)) ≤ (k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ)) := by
        have hmul : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((n : ℝ) / 2) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hk_ub (by positivity)
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 1000 * (L n : ℝ))
        have heq : (k : ℝ) * ((n : ℝ) / 2) / (1000 * (L n : ℝ)) =
            (k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ)) := by ring
        linarith only [hdiv, heq]
      linarith only [h1, h2]
    calc (2 : ℝ) ^ (n : ℝ) * ((narrowCount k w₁ : ℝ) * (b l : ℝ) / (b n : ℝ))
        = (2 : ℝ) ^ (n : ℝ) * (narrowCount k w₁ : ℝ) * ((b l : ℝ) / (b n : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((L n : ℝ) * (k : ℝ) * ((w₁ : ℝ) + 2)) *
          (2 : ℝ) ^ (-(k : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hnar (by positivity)) hrat
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) + (L n : ℝ) * (k : ℝ) * ((w₁ : ℝ) + 2) +
            (-(k : ℝ) * (n : ℝ) / (80 * (L n : ℝ)))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hkn_lb : (n : ℝ) ^ 2 / (16000 * (L n : ℝ) ^ 2) ≤
              (k : ℝ) * (n : ℝ) / (100 * (L n : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hk_lb (by positivity : (0 : ℝ) ≤ (n : ℝ))
            have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 100 * (L n : ℝ))
            have heq : (n : ℝ) / (160 * (L n : ℝ)) * (n : ℝ) / (100 * (L n : ℝ)) =
                (n : ℝ) ^ 2 / (16000 * (L n : ℝ) ^ 2) := by
              field_simp; ring
            linarith only [hdiv, heq]
          have hdom : 3 * (n : ℝ) * (L n : ℝ) ≤ (n : ℝ) ^ 2 / (16000 * (L n : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have h1 : 48000 * (L n : ℝ) ^ 3 ≤ (n : ℝ) := by
              have hnn : (0 : ℝ) ≤ (L n : ℝ) ^ 3 := by positivity
              linarith only [hL3_le, hnn]
            have heq : 3 * (n : ℝ) * (L n : ℝ) * (16000 * (L n : ℝ) ^ 2) =
                (n : ℝ) * (48000 * (L n : ℝ) ^ 3) := by ring
            rw [heq, sq]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hfrac : (k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ)) +
              -(k : ℝ) * (n : ℝ) / (80 * (L n : ℝ)) ≤
              -((k : ℝ) * (n : ℝ) / (100 * (L n : ℝ))) := by
            have heq : (k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ)) +
                -(k : ℝ) * (n : ℝ) / (80 * (L n : ℝ)) =
                -(24 * ((k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ)))) := by ring
            have hpos_kn : 0 ≤ (k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ)) := by positivity
            have heq2 : (k : ℝ) * (n : ℝ) / (100 * (L n : ℝ)) =
                20 * ((k : ℝ) * (n : ℝ) / (2000 * (L n : ℝ))) := by ring
            linarith only [heq, heq2, hpos_kn]
          have hkL : 2 * (k : ℝ) * (L n : ℝ) ≤ (n : ℝ) * (L n : ℝ) := by
            have := mul_le_mul_of_nonneg_right hk_ub (le_of_lt hLpos)
            linarith only [this]
          have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
          nlinarith only [hnar_exp, hkn_lb, hdom, hfrac, hkL, hL3, hL1_le, hnR]
  -- Term B3
  have hB3 : (2 : ℝ) ^ (n : ℝ) * ((b k : ℝ) * (narrowCount l w₂ : ℝ) / (b n : ℝ)) ≤
      (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
    have hnar : (narrowCount l w₂ : ℝ) ≤ (2 : ℝ) ^ ((L n : ℝ) * (l : ℝ) * ((w₂ : ℝ) + 2)) :=
      narrowCount_le_two_rpow l w₂ n hw₂_le (Nat.sub_le n k)
    have hw2_ub : (w₂ : ℝ) ≤ (l : ℝ) / (1000 * (L n : ℝ) ^ 2) := by
      have := div_nat_cast_le l d hd_pos
      push_cast [d] at this
      exact this
    have hnar_exp : (L n : ℝ) * (l : ℝ) * ((w₂ : ℝ) + 2) ≤
        (l : ℝ) ^ 2 / (1000 * (L n : ℝ)) + 2 * (l : ℝ) * (L n : ℝ) := by
      have h1 : (L n : ℝ) * (l : ℝ) * (w₂ : ℝ) ≤ (l : ℝ) ^ 2 / (1000 * (L n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hw2_ub (by positivity : (0 : ℝ) ≤ (L n : ℝ) * (l : ℝ))
        have heq : (L n : ℝ) * (l : ℝ) * ((l : ℝ) / (1000 * (L n : ℝ) ^ 2)) =
            (l : ℝ) ^ 2 / (1000 * (L n : ℝ)) := by
          field_simp
        linarith only [hmul, heq]
      linarith only [h1]
    by_cases hk3 : n / 3 ≤ k
    · -- Subcase B3a: k ≥ n / 3
      have hrat : (b k : ℝ) / (b n : ℝ) ≤ (2 : ℝ) ^ (-(l : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) :=
        hrat_fn k hk3 (by omega)
      calc (2 : ℝ) ^ (n : ℝ) * ((b k : ℝ) * (narrowCount l w₂ : ℝ) / (b n : ℝ))
          = (2 : ℝ) ^ (n : ℝ) * (narrowCount l w₂ : ℝ) * ((b k : ℝ) / (b n : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((L n : ℝ) * (l : ℝ) * ((w₂ : ℝ) + 2)) *
            (2 : ℝ) ^ (-(l : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hnar (by positivity)) hrat
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) + (L n : ℝ) * (l : ℝ) * ((w₂ : ℝ) + 2) +
              (-(l : ℝ) * (n : ℝ) / (80 * (L n : ℝ)))) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hl2 : (l : ℝ) ^ 2 / (1000 * (L n : ℝ)) ≤
                (l : ℝ) * (n : ℝ) / (1000 * (L n : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [sq]; exact mul_le_mul_of_nonneg_left hl_ub (by positivity)
            have hfrac : (l : ℝ) * (n : ℝ) / (1000 * (L n : ℝ)) +
                -(l : ℝ) * (n : ℝ) / (80 * (L n : ℝ)) ≤
                -((l : ℝ) * (n : ℝ) / (100 * (L n : ℝ))) := by
              have heq : (l : ℝ) * (n : ℝ) / (1000 * (L n : ℝ)) +
                  -(l : ℝ) * (n : ℝ) / (80 * (L n : ℝ)) =
                  -(92 * ((l : ℝ) * (n : ℝ) / (8000 * (L n : ℝ)))) := by ring
              have heq2 : (l : ℝ) * (n : ℝ) / (100 * (L n : ℝ)) =
                  80 * ((l : ℝ) * (n : ℝ) / (8000 * (L n : ℝ))) := by ring
              have hpos_ln : 0 ≤ (l : ℝ) * (n : ℝ) / (8000 * (L n : ℝ)) := by positivity
              linarith only [heq, heq2, hpos_ln]
            have hln_lb : (n : ℝ) ^ 2 / (200 * (L n : ℝ)) ≤
                (l : ℝ) * (n : ℝ) / (100 * (L n : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_right hl_lb (by positivity : (0 : ℝ) ≤ (n : ℝ))
              have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 100 * (L n : ℝ))
              have heq : (n : ℝ) / 2 * (n : ℝ) / (100 * (L n : ℝ)) =
                  (n : ℝ) ^ 2 / (200 * (L n : ℝ)) := by field_simp; ring
              linarith only [hdiv, heq]
            have hdom : 4 * (n : ℝ) * (L n : ℝ) ≤ (n : ℝ) ^ 2 / (200 * (L n : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]
              have h1 : 800 * (L n : ℝ) ^ 2 ≤ (n : ℝ) := by
                have hnn : (0 : ℝ) ≤ (L n : ℝ) ^ 2 := by positivity
                linarith only [hL2_le, hnn]
              have heq : 4 * (n : ℝ) * (L n : ℝ) * (200 * (L n : ℝ)) =
                  (n : ℝ) * (800 * (L n : ℝ) ^ 2) := by ring
              rw [heq, sq (n : ℝ)]
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
            have hlL : 2 * (l : ℝ) * (L n : ℝ) ≤ 2 * (n : ℝ) * (L n : ℝ) := by
              have := mul_le_mul_of_nonneg_right hl_ub (le_of_lt hLpos)
              linarith only [this]
            have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
            nlinarith only [hnar_exp, hl2, hfrac, hln_lb, hdom, hlL, hL3, hL1_le, hnR]
    · -- Subcase B3b: k < n / 3
      have hbk : (b k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 9) := by
        have h1 : (b k : ℝ) ≤ (2 : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast b_le_two_pow_sq k
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have h3k : 3 * k ≤ n := by omega
        have h3kR : 3 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3k
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
        push_cast
        nlinarith only [h3kR, hk_nn]
      have hbn : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) ≤ (b n : ℝ) := two_rpow_le_b n
      calc (2 : ℝ) ^ (n : ℝ) * ((b k : ℝ) * (narrowCount l w₂ : ℝ) / (b n : ℝ))
          ≤ (2 : ℝ) ^ (n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 9) *
              (2 : ℝ) ^ ((L n : ℝ) * (l : ℝ) * ((w₂ : ℝ) + 2)) /
              (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity)
                (mul_le_mul hbk hnar (by positivity) (by positivity))
                (by positivity) hbn)
              (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) ^ 2 / 9 +
              (L n : ℝ) * (l : ℝ) * ((w₂ : ℝ) + 2) - ((n : ℝ) ^ 2 / 4 - 1)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hl2 : (l : ℝ) ^ 2 / (1000 * (L n : ℝ)) ≤ (n : ℝ) ^ 2 / 1000 := by
              have h1 : (l : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
                have hl_nn : (0 : ℝ) ≤ (l : ℝ) := by positivity
                nlinarith only [hl_ub, hl_nn]
              have h2 : (l : ℝ) ^ 2 / (1000 * (L n : ℝ)) ≤ (n : ℝ) ^ 2 / (1000 * (L n : ℝ)) :=
                div_le_div_of_nonneg_right h1 (by positivity)
              have h3 : (n : ℝ) ^ 2 / (1000 * (L n : ℝ)) ≤ (n : ℝ) ^ 2 / 1000 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hnsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
                nlinarith only [hL3, hnsq]
              exact h2.trans h3
            have hlL : 2 * (l : ℝ) * (L n : ℝ) ≤ 2 * (n : ℝ) * (L n : ℝ) := by
              have := mul_le_mul_of_nonneg_right hl_ub (le_of_lt hLpos)
              linarith only [this]
            have hnR : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
            nlinarith only [hnar_exp, hl2, hlL, hL3, hL1_le, hnR]
  -- Combine B1 + B2 + B3
  calc (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ) / (b n : ℝ)
      = (n.choose k : ℝ) * ((b k : ℝ) * (b l : ℝ) / (b n : ℝ)) := by
        simp only [l]; ring
    _ ≤ (2 : ℝ) ^ (n : ℝ) * ((b k : ℝ) * (b l : ℝ) / (b n : ℝ)) :=
        mul_le_mul_of_nonneg_right hch_2n (by positivity)
    _ ≤ (2 : ℝ) ^ (n : ℝ) *
        (((wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ) +
          (narrowCount k w₁ : ℝ) * (b l : ℝ) +
          (b k : ℝ) * (narrowCount l w₂ : ℝ)) / (b n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hprod_split (le_of_lt hbn_pos)) (by positivity)
    _ = (2 : ℝ) ^ (n : ℝ) * ((wideCount k w₁ : ℝ) * (wideCount l w₂ : ℝ) / (b n : ℝ)) +
        (2 : ℝ) ^ (n : ℝ) * ((narrowCount k w₁ : ℝ) * (b l : ℝ) / (b n : ℝ)) +
        (2 : ℝ) ^ (n : ℝ) * ((b k : ℝ) * (narrowCount l w₂ : ℝ) / (b n : ℝ)) := by
        ring
    _ ≤ (2 : ℝ) ^ (-2 * (L n : ℝ)) + (2 : ℝ) ^ (-2 * (L n : ℝ)) +
        (2 : ℝ) ^ (-2 * (L n : ℝ)) := by linarith only [hB1, hB2, hB3]
    _ = 3 * (2 : ℝ) ^ (-2 * (L n : ℝ)) := by ring

lemma middle_b_sum_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ))
      atTop (nhds 0) := by
  rcases iterated_ratio with ⟨N₁, hN₁⟩
  have hev := eventually_L_pow_le 1000000000
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₂, hN₂⟩
  have hlower : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ (∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ) :=
    Filter.Eventually.of_forall fun n =>
      div_nonneg (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
  have hupper : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ) ≤
      8 * ((n : ℝ) + 1)⁻¹ := by
    rw [Filter.eventually_atTop]
    refine ⟨max (max N₁ N₂) 12, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn12 : 12 ≤ n := le_trans (le_max_right _ _) hn
    have hL5 : 1000000000 * (L n : ℝ) ^ 5 ≤ (n : ℝ) := hN₂ n hn2
    have hL3 : (3 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast L_ge_three n
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hL2_le : 1000000000 * (L n : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ (L n : ℝ) := by
      rw [Real.rpow_natCast]
      have : n ≤ 2 ^ (L n) := (Nat.le_succ n).trans (succ_le_two_pow_L n)
      exact_mod_cast this
    -- Symmetry reduction: sum over Ico 1 n ≤ 2 * sum over Icc 1 (n / 2)
    let f : ℕ → ℝ := fun k => (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ) / (b n : ℝ)
    have hf_nn : ∀ k, 0 ≤ f k := fun k => by positivity
    have hf_symm : ∀ k ∈ Finset.Icc 1 (n / 2), f (n - k) = f k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkn : k ≤ n := by omega
      simp only [f, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
      ring
    have hsum_eq :
        (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ) =
        ∑ k ∈ Finset.Ico 1 n, f k := by
      rw [Finset.sum_div]
    rw [hsum_eq]
    have hsymm_le : ∑ k ∈ Finset.Ico 1 n, f k ≤ 2 * ∑ k ∈ Finset.Icc 1 (n / 2), f k := by
      let S₁ := Finset.Icc 1 (n / 2)
      let S₂ := S₁.image (fun k => n - k)
      have hsub : Finset.Ico 1 n ⊆ S₁ ∪ S₂ := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_union]
        by_cases hle : k ≤ n / 2
        · exact Or.inl (Finset.mem_Icc.mpr ⟨hk.1, hle⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf_nn k)
      have h2 : ∑ k ∈ S₁ ∪ S₂, f k ≤ ∑ k ∈ S₁, f k + ∑ k ∈ S₂, f k := by
        have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := f)
        have hinter_nn : 0 ≤ ∑ k ∈ S₁ ∩ S₂, f k := Finset.sum_nonneg fun k _ => hf_nn k
        linarith
      have h3 : ∑ k ∈ S₂, f k = ∑ k ∈ S₁, f k := by
        rw [Finset.sum_image]
        · exact Finset.sum_congr rfl hf_symm
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
          dsimp only at hxy
          omega
      linarith
    -- Split Icc 1 (n / 2) at K := n / (160 * L n)
    let K : ℕ := n / (160 * L n)
    have hpart : Finset.Icc 1 (n / 2) =
        (Finset.Icc 1 (n / 2)).filter (fun k => k ≤ K) ∪
        (Finset.Icc 1 (n / 2)).filter (fun k => ¬ (k ≤ K)) := by
      ext k; simp only [mem_union, mem_filter]; tauto
    have hpart_disj : Disjoint ((Finset.Icc 1 (n / 2)).filter (fun k => k ≤ K))
        ((Finset.Icc 1 (n / 2)).filter (fun k => ¬ (k ≤ K))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hhalf_le : ∑ k ∈ Finset.Icc 1 (n / 2), f k ≤ 4 * ((n : ℝ) + 1)⁻¹ := by
      rw [hpart, Finset.sum_union hpart_disj]
      -- Subcase A: 1 ≤ k ≤ K
      have hsumA : ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => k ≤ K), f k ≤
          ((n : ℝ) + 1)⁻¹ := by
        have htermA : ∀ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => k ≤ K),
            f k ≤ (2 : ℝ) ^ ((L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ))) := by
          intro k hk
          simp only [mem_filter, mem_Icc] at hk
          rcases hk with ⟨⟨hk1, hkhalf⟩, hkK⟩
          have hkR_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hch : (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (L n : ℝ)) := by
            have h1 : n.choose k ≤ n ^ k := choose_le_pow_self n k
            have h2 : n ^ k ≤ (2 ^ (L n)) ^ k :=
              Nat.pow_le_pow_left ((Nat.le_succ n).trans (succ_le_two_pow_L n)) k
            have h3 : (n.choose k : ℝ) ≤ ((2 ^ (L n * k) : ℕ) : ℝ) := by
              rw [pow_mul]; exact_mod_cast h1.trans h2
            calc (n.choose k : ℝ) ≤ ((2 ^ (L n * k) : ℕ) : ℝ) := h3
              _ = (2 : ℝ) ^ ((L n * k : ℕ) : ℝ) := by
                  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
              _ = (2 : ℝ) ^ ((k : ℝ) * (L n : ℝ)) := by
                  congr 1; push_cast; ring
          have hbk : (b k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (n : ℝ) / (160 * (L n : ℝ))) := by
            have h1 : (b k : ℝ) ≤ (2 : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]; exact_mod_cast b_le_two_pow_sq k
            refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            have hk_ub : (k : ℝ) ≤ (n : ℝ) / (160 * (L n : ℝ)) := by
              have h1' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
              have h2' := div_nat_cast_le n (160 * L n) (by have := L_ge_three n; omega)
              push_cast at h2'
              exact h1'.trans h2'
            have hmul := mul_le_mul_of_nonneg_left hk_ub (by positivity : (0 : ℝ) ≤ (k : ℝ))
            push_cast
            linarith [mul_div_assoc (k : ℝ) (n : ℝ) (160 * (L n : ℝ))]
          have hrat : (b (n - k) : ℝ) / (b n : ℝ) ≤
              (2 : ℝ) ^ (-(k : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
            have h := hN₁ n hn1 (n - k) (by omega) (Nat.sub_le n k)
            rwa [Nat.sub_sub_self (by omega)] at h
          have hf_eq : f k = (n.choose k : ℝ) * (b k : ℝ) * ((b (n - k) : ℝ) / (b n : ℝ)) := by
            simp only [f]; ring
          rw [hf_eq]
          calc (n.choose k : ℝ) * (b k : ℝ) * ((b (n - k) : ℝ) / (b n : ℝ))
              ≤ (2 : ℝ) ^ ((k : ℝ) * (L n : ℝ)) *
                (2 : ℝ) ^ ((k : ℝ) * (n : ℝ) / (160 * (L n : ℝ))) *
                (2 : ℝ) ^ (-(k : ℝ) * (n : ℝ) / (80 * (L n : ℝ))) := by
                refine mul_le_mul (mul_le_mul hch hbk (by positivity) (by positivity)) hrat
                  (by positivity) (by positivity)
            _ = (2 : ℝ) ^ ((k : ℝ) * ((L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ)))) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                congr 1; ring
            _ ≤ (2 : ℝ) ^ ((L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ))) := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hneg : (L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ)) ≤ 0 := by
                  rw [sub_nonpos, le_div_iff₀ (by positivity)]
                  linarith
                nlinarith only [hkR_ge1, hneg]
        calc ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => k ≤ K), f k
            ≤ ∑ _k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => k ≤ K),
                (2 : ℝ) ^ ((L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ))) :=
              Finset.sum_le_sum htermA
          _ ≤ (n : ℝ) * (2 : ℝ) ^ ((L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : ((Finset.Icc 1 (n / 2)).filter (fun k => k ≤ K)).card ≤ n := by
                calc _ ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_filter_le _ _
                  _ ≤ n := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
          _ ≤ (2 : ℝ) ^ (L n : ℝ) * (2 : ℝ) ^ ((L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ))) :=
              mul_le_mul_of_nonneg_right hn_le_2L (by positivity)
          _ = (2 : ℝ) ^ (2 * (L n : ℝ) - (n : ℝ) / (160 * (L n : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-(L n : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have h3 : 3 * (L n : ℝ) ≤ (n : ℝ) / (160 * (L n : ℝ)) := by
                rw [le_div_iff₀ (by positivity)]
                linarith
              linarith
          _ ≤ ((n : ℝ) + 1)⁻¹ := two_rpow_neg_L_le n
      -- Subcase B: K < k ≤ n / 2
      have hsumB : ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => ¬ (k ≤ K)), f k ≤
          3 * ((n : ℝ) + 1)⁻¹ := by
        have htermB : ∀ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => ¬ (k ≤ K)),
            f k ≤ 3 * (2 : ℝ) ^ (-2 * (L n : ℝ)) := by
          intro k hk
          simp only [mem_filter, mem_Icc, not_le] at hk
          exact middle_term_subcaseB hn12 hL5 (hN₁ n hn1) hk.1.1 hk.1.2 hk.2
        calc ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => ¬ (k ≤ K)), f k
            ≤ ∑ _k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => ¬ (k ≤ K)),
                (3 * (2 : ℝ) ^ (-2 * (L n : ℝ))) :=
              Finset.sum_le_sum htermB
          _ ≤ (n : ℝ) * (3 * (2 : ℝ) ^ (-2 * (L n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : ((Finset.Icc 1 (n / 2)).filter (fun k => ¬ (k ≤ K))).card ≤ n := by
                calc _ ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_filter_le _ _
                  _ ≤ n := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
          _ ≤ (2 : ℝ) ^ (L n : ℝ) * (3 * (2 : ℝ) ^ (-2 * (L n : ℝ))) :=
              mul_le_mul_of_nonneg_right hn_le_2L (by positivity)
          _ = 3 * (2 : ℝ) ^ (-(L n : ℝ)) := by
              have : (2 : ℝ) ^ (L n : ℝ) * (2 : ℝ) ^ (-2 * (L n : ℝ)) =
                  (2 : ℝ) ^ (-(L n : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
              linarith
          _ ≤ 3 * ((n : ℝ) + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left (two_rpow_neg_L_le n) (by norm_num)
      linarith
    linarith
  have hlim_up : Tendsto (fun n : ℕ => 8 * ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    simpa using tendsto_inv_add_one.const_mul 8
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlower hupper

lemma middle_Q_sum_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (Q k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ))
      atTop (nhds 0) := by
  rcases exists_Q_le_const_mul_b with ⟨C₀, hC₀_nn, hC₀⟩
  have hlower : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ (∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * (Q k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ) :=
    Filter.Eventually.of_forall fun n =>
      div_nonneg (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
  have hupper : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (Q k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ) ≤
      C₀ * ((∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ)) := by
    refine Filter.Eventually.of_forall fun n => ?_
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    calc (n.choose k : ℝ) * (Q k : ℝ) * (b (n - k) : ℝ)
        ≤ (n.choose k : ℝ) * (C₀ * (b k : ℝ)) * (b (n - k) : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC₀ k) (by positivity))
            (by positivity)
      _ = C₀ * ((n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ)) := by ring
  have hlim_up : Tendsto (fun n : ℕ =>
      C₀ * ((∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * (b k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ))) atTop (nhds 0) := by
    simpa using middle_b_sum_tendsto_zero.const_mul C₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlower hupper

/-! ### Part 7: Final Assembly -/

lemma a_div_b_eq (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) / (b n : ℝ) =
    1 + (Q n : ℝ) / (b n : ℝ) +
      (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (Q k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ) := by
  have hsum := a_eq_sum n
  have hrange : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)] at hsum
  simp only [Nat.choose_zero_right, Q_zero, Nat.sub_zero, one_mul,
    Nat.choose_self, Nat.sub_self, b_zero, mul_one] at hsum
  have hR : (a n : ℝ) = (b n : ℝ) + (Q n : ℝ) +
      ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (Q k : ℝ) * (b (n - k) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hsum
    push_cast at this
    linarith
  have hbn_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast b_pos n
  rw [hR, add_div, add_div, div_self (ne_of_gt hbn_pos)]

theorem main_proof :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 2) := by
  have hlim : Tendsto (fun n : ℕ =>
      (1 : ℝ) + (Q n : ℝ) / (b n : ℝ) +
      (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (Q k : ℝ) * (b (n - k) : ℝ)) / (b n : ℝ))
      atTop (nhds 2) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add Q_div_b_tendsto_one
    have h2 := h1.add middle_Q_sum_tendsto_zero
    norm_num at h2
    exact h2
  refine hlim.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  exact ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun n hn => (a_div_b_eq n hn).symm⟩

end OMA.S_oeis_a369778.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a369778.main :=
  OMA.S_oeis_a369778.Proof.main_proof

