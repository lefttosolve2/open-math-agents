import OMAStatements.S_mo_320091

namespace OMA.P_mo_320091

open Finset Filter Topology OMA.S_mo_320091
open scoped BigOperators

private abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma card_pairs_mul_two (n : ℕ) : 2 * Fintype.card (Pairs n) = n * (n - 1) := by
  have h1 : Fintype.card (Pairs n) + Fintype.card (Pairs n) + n = n * n := by
    let offDiag := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    let ltSet := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    let gtSet := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
    let eqSet := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
    have hlt : ltSet.card = Fintype.card (Pairs n) := by
      rw [Fintype.card_subtype]
    have hgt : gtSet.card = ltSet.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    have heq : eqSet.card = n := by
      have : eqSet.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
        · intro i _; exact ⟨(i, i), by simp [eqSet], rfl⟩
      simpa using this
    have hunion : ltSet ∪ gtSet ∪ eqSet = Finset.univ := by
      ext ⟨a, b⟩
      simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint ltSet gtSet := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h | h <;> exact ne_of_lt h (by simp [h2])
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hgt, hlt, heq] at htot
    simpa [Fintype.card_prod, Fintype.card_fin] using htot
  cases n with
  | zero => simp at h1 ⊢
  | succ k =>
    have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

private lemma not_deficient2_iff {n : ℕ} (T : Table n) :
    ¬ Deficient 2 T ↔ ∀ p : Pairs n,
      2 < ({T p.1.1 p.1.1, T p.1.1 p.1.2, T p.1.2 p.1.1, T p.1.2 p.1.2} : Finset (Fin n)).card := by
  unfold Deficient
  push Not
  constructor
  · intro h ⟨⟨i, j⟩, hij⟩
    have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij.ne
    have hgt := h {i, j} hcard
    have himg : Finset.image (fun q : Fin n × Fin n => T q.1 q.2) ({i, j} ×ˢ {i, j}) =
        {T i i, T i j, T j i, T j j} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩ <;> tauto
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨i, i, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
        · exact ⟨i, j, ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩
        · exact ⟨j, i, ⟨Or.inr rfl, Or.inl rfl⟩, rfl⟩
        · exact ⟨j, j, ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩
    rwa [himg] at hgt
  · intro h s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 := h ⟨(a, b), hlt⟩
      have himg : Finset.image (fun q : Fin n × Fin n => T q.1 q.2) ({a, b} ×ˢ {a, b}) =
          {T a a, T a b, T b a, T b b} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.exists]
        constructor
        · rintro ⟨u, v, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨a, a, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
          · exact ⟨a, b, ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩
          · exact ⟨b, a, ⟨Or.inr rfl, Or.inl rfl⟩, rfl⟩
          · exact ⟨b, b, ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩
      rwa [himg]
    · have h1 := h ⟨(b, a), hgt⟩
      have himg : Finset.image (fun q : Fin n × Fin n => T q.1 q.2) ({a, b} ×ˢ {a, b}) =
          {T b b, T b a, T a b, T a a} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.exists]
        constructor
        · rintro ⟨u, v, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨b, b, ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩
          · exact ⟨b, a, ⟨Or.inr rfl, Or.inl rfl⟩, rfl⟩
          · exact ⟨a, b, ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩
          · exact ⟨a, a, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
      rwa [himg]

private def goodCount (n : ℕ) (a b : Fin n) : ℕ :=
  Fintype.card {xy : Fin n × Fin n // 2 < ({a, xy.1, xy.2, b} : Finset (Fin n)).card}

private lemma goodCount_eq_same {n : ℕ} (a : Fin n) :
    goodCount n a a = (n - 1) * (n - 2) := by
  unfold goodCount
  have hiff : ∀ xy : Fin n × Fin n,
      2 < ({a, xy.1, xy.2, a} : Finset (Fin n)).card ↔ xy.1 ≠ a ∧ xy.2 ≠ a ∧ xy.1 ≠ xy.2 := by
    intro ⟨x, y⟩
    have hset : ({a, x, y, a} : Finset (Fin n)) = {a, x, y} := by
      ext z; simp; tauto
    rw [hset]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro hxa; dsimp only at hxa
        have hle : ({a, x, y} : Finset (Fin n)).card ≤ 2 := by
          rw [hxa, show ({a, a, y} : Finset (Fin n)) = {a, y} by ext z; simp]
          exact (Finset.card_insert_le _ _).trans (by simp)
        omega
      · intro hya; dsimp only at hya
        have hle : ({a, x, y} : Finset (Fin n)).card ≤ 2 := by
          rw [hya, show ({a, x, a} : Finset (Fin n)) = {a, x} by ext z; simp; tauto]
          exact (Finset.card_insert_le _ _).trans (by simp)
        omega
      · intro hxy; dsimp only at hxy
        have hle : ({a, x, y} : Finset (Fin n)).card ≤ 2 := by
          rw [hxy, show ({a, y, y} : Finset (Fin n)) = {a, y} by ext z; simp]
          exact (Finset.card_insert_le _ _).trans (by simp)
        omega
    · rintro ⟨h1, h2, h3⟩
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [h3]
      · simp [Ne.symm h1, Ne.symm h2]
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun xy : Fin n × Fin n => 2 < ({a, xy.1, xy.2, a} : Finset (Fin n)).card) =
      (Finset.univ.erase a).biUnion (fun x => ((Finset.univ.erase a).erase x).image (fun y => (x, y))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨x, ⟨h1, trivial⟩, y, ⟨Ne.symm h3, h2, trivial⟩, rfl, rfl⟩
    · rintro ⟨x', ⟨hx', _⟩, y', ⟨hyx, hy', _⟩, rfl, rfl⟩
      exact ⟨hx', hy', Ne.symm hyx⟩
  rw [hfilt, Finset.card_biUnion]
  · have hinner : ∀ x ∈ Finset.univ.erase a,
        (((Finset.univ.erase a).erase x).image (fun y => (x, y))).card = n - 2 := by
      intro x hx
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem hx, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨y₁, _, rfl⟩
    rcases hp2 with ⟨y₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private lemma goodCount_eq_diff {n : ℕ} {a b : Fin n} (hab : a ≠ b) (hn : 2 ≤ n) :
    goodCount n a b = (n - 2) * (n + 2) := by
  unfold goodCount
  have hiff : ∀ xy : Fin n × Fin n,
      2 < ({a, xy.1, xy.2, b} : Finset (Fin n)).card ↔ ¬ (xy.1 ∈ ({a, b} : Finset (Fin n)) ∧ xy.2 ∈ ({a, b} : Finset (Fin n))) := by
    intro ⟨x, y⟩
    have hsub : ({a, b} : Finset (Fin n)) ⊆ {a, x, y, b} := by
      intro z hz; simp at hz ⊢; tauto
    constructor
    · intro h ⟨hx, hy⟩
      have heq : ({a, x, y, b} : Finset (Fin n)) = {a, b} := by
        apply Finset.Subset.antisymm _ hsub
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz hx hy ⊢
        rcases hz with rfl | rfl | rfl | rfl <;> tauto
      rw [heq, Finset.card_pair hab] at h; omega
    · intro hnot
      have hex : ∃ z ∈ ({a, x, y, b} : Finset (Fin n)), z ∉ ({a, b} : Finset (Fin n)) := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hall x (by simp), hall y (by simp)⟩
      rcases hex with ⟨z, hz1, hz2⟩
      have hss : ({a, b} : Finset (Fin n)) ⊂ {a, x, y, b} :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hz2 (heq ▸ hz1)⟩
      have hlt := Finset.card_lt_card hss
      rw [Finset.card_pair hab] at hlt
      exact hlt
  rw [Fintype.card_subtype]
  have hcomp :
      (Finset.univ.filter fun xy : Fin n × Fin n => 2 < ({a, xy.1, xy.2, b} : Finset (Fin n)).card).card +
      (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ∈ ({a, b} : Finset (Fin n)) ∧ xy.2 ∈ ({a, b} : Finset (Fin n))).card =
      n * n := by
    have h1 : (Finset.univ.filter fun xy : Fin n × Fin n => 2 < ({a, xy.1, xy.2, b} : Finset (Fin n)).card) =
        Finset.univ.filter fun xy : Fin n × Fin n => ¬ (xy.1 ∈ ({a, b} : Finset (Fin n)) ∧ xy.2 ∈ ({a, b} : Finset (Fin n))) := by
      ext xy; simp [hiff]
    rw [h1, add_comm, Finset.card_filter_add_card_filter_not]
    simp [Fintype.card_prod, Fintype.card_fin]
  have hbad : (Finset.univ.filter fun xy : Fin n × Fin n =>
      xy.1 ∈ ({a, b} : Finset (Fin n)) ∧ xy.2 ∈ ({a, b} : Finset (Fin n))).card = 4 := by
    have heq : (Finset.univ.filter fun xy : Fin n × Fin n =>
        xy.1 ∈ ({a, b} : Finset (Fin n)) ∧ xy.2 ∈ ({a, b} : Finset (Fin n))) =
        ({a, b} : Finset (Fin n)) ×ˢ ({a, b} : Finset (Fin n)) := by
      ext xy; simp
    rw [heq, Finset.card_product, Finset.card_pair hab]
  rw [hbad] at hcomp
  have hmul : (n - 2) * (n + 2) + 4 = n * n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left]
    ring
  omega

private def eqPairs {n : ℕ} (d : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun p : Pairs n => d p.1.1 = d p.1.2).card

private lemma card_not_deficient2 (n : ℕ) :
    Nat.card {T : Table n // ¬ Deficient 2 T} =
      ∑ d : Fin n → Fin n, ∏ p : Pairs n, goodCount n (d p.1.1) (d p.1.2) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : {T : Table n // ¬ Deficient 2 T} ≃
      Σ d : Fin n → Fin n, ∀ p : Pairs n,
        {xy : Fin n × Fin n // 2 < ({d p.1.1, xy.1, xy.2, d p.1.2} : Finset (Fin n)).card} :=
    { toFun := fun ⟨T, hT⟩ =>
        ⟨fun i => T i i, fun p => ⟨(T p.1.1 p.1.2, T p.1.2 p.1.1), (not_deficient2_iff T).mp hT p⟩⟩
      invFun := fun ⟨d, f⟩ =>
        ⟨fun i j =>
          if h : i < j then (f ⟨(i, j), h⟩).1.1
          else if h' : j < i then (f ⟨(j, i), h'⟩).1.2
          else d i,
         (not_deficient2_iff _).mpr fun p => by
           have hlt : p.1.1 < p.1.2 := p.2
           have hnot1 : ¬ p.1.1 < p.1.1 := lt_irrefl _
           have hnot2 : ¬ p.1.2 < p.1.2 := lt_irrefl _
           have hnot3 : ¬ p.1.2 < p.1.1 := lt_asymm hlt
           simpa [hnot1, hnot2, hlt, hnot3] using (f p).2⟩
      left_inv := fun ⟨T, hT⟩ => by
        apply Subtype.ext; ext i j
        dsimp only
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp
        · simp [lt_asymm h, h]
      right_inv := fun ⟨d, f⟩ => by
        refine Sigma.ext (funext fun i => by simp) ?_
        refine Function.hfunext rfl fun p _ hp => ?_
        subst hp
        rcases p with ⟨⟨i, j⟩, hij⟩
        refine (Subtype.heq_iff_coe_eq (fun _ => by simp)).mpr ?_
        simp [hij, lt_asymm hij] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.card_pi]
  rfl

private lemma sum_eqPairs (n : ℕ) (hn : 1 ≤ n) :
    (∑ d : Fin n → Fin n, (eqPairs d : ℝ)) =
      (Fintype.card (Pairs n) : ℝ) * (n : ℝ) ^ (n - 1) := by
  have h1 : ∑ d : Fin n → Fin n, (eqPairs d : ℝ) =
      ∑ p : Pairs n, ((Finset.univ.filter fun d : Fin n → Fin n => d p.1.1 = d p.1.2).card : ℝ) := by
    unfold eqPairs
    simp_rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  rw [h1]
  have hpair : ∀ p : Pairs n,
      ((Finset.univ.filter fun d : Fin n → Fin n => d p.1.1 = d p.1.2).card : ℝ) =
      (n : ℝ) ^ (n - 1) := by
    intro ⟨⟨i, j⟩, hij⟩
    let e : {d : Fin n → Fin n // d i = d j} ≃ ({k : Fin n // k ≠ j} → Fin n) :=
      { toFun := fun d k => d.1 k.1
        invFun := fun f =>
          ⟨fun k => if hk : k = j then f ⟨i, hij.ne⟩ else f ⟨k, hk⟩,
           by simp [hij.ne]⟩
        left_inv := fun ⟨d, hd⟩ => by
          apply Subtype.ext; ext k
          by_cases hk : k = j
          · subst hk; simp [hd]
          · simp [hk]
        right_inv := fun f => by
          ext ⟨k, hk⟩; simp [hk] }
    have hcard : (Finset.univ.filter fun d : Fin n → Fin n => d i = d j).card = n ^ (n - 1) := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    exact_mod_cast hcard
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_eqPairs_sq (n : ℕ) (hn : 3 ≤ n) :
    (∑ d : Fin n → Fin n, (eqPairs d : ℝ) ^ 2) =
      (Fintype.card (Pairs n) : ℝ) * (n : ℝ) ^ (n - 1) +
      ((Fintype.card (Pairs n) : ℝ) ^ 2 - (Fintype.card (Pairs n) : ℝ)) * (n : ℝ) ^ (n - 2) := by
  have h1 : ∑ d : Fin n → Fin n, (eqPairs d : ℝ) ^ 2 =
      ∑ p : Pairs n, ∑ q : Pairs n,
        ((Finset.univ.filter fun d : Fin n → Fin n => d p.1.1 = d p.1.2 ∧ d q.1.1 = d q.1.2).card : ℝ) := by
    have hsq : ∀ d : Fin n → Fin n, (eqPairs d : ℝ) ^ 2 =
        ∑ p : Pairs n, ∑ q : Pairs n, if d p.1.1 = d p.1.2 ∧ d q.1.1 = d q.1.2 then (1 : ℝ) else 0 := by
      intro d
      rw [sq, eqPairs, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;> first | tauto | simp
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [h1]
  have hcount : ∀ p q : Pairs n,
      ((Finset.univ.filter fun d : Fin n → Fin n => d p.1.1 = d p.1.2 ∧ d q.1.1 = d q.1.2).card : ℝ) =
      if p = q then (n : ℝ) ^ (n - 1) else (n : ℝ) ^ (n - 2) := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true, and_self]
      rcases p with ⟨⟨i, j⟩, hij⟩
      let e : {d : Fin n → Fin n // d i = d j} ≃ ({k : Fin n // k ≠ j} → Fin n) :=
        { toFun := fun d k => d.1 k.1
          invFun := fun f =>
            ⟨fun k => if hk : k = j then f ⟨i, hij.ne⟩ else f ⟨k, hk⟩,
             by simp [hij.ne]⟩
          left_inv := fun ⟨d, hd⟩ => by
            apply Subtype.ext; ext k
            by_cases hk : k = j
            · subst hk; simp [hd]
            · simp [hk]
          right_inv := fun f => by ext ⟨k, hk⟩; simp [hk] }
      have hcard : (Finset.univ.filter fun d : Fin n → Fin n => d i = d j).card = n ^ (n - 1) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      exact_mod_cast hcard
    · simp only [hpq, ite_false]
      -- Find two distinct coordinates u, v whose values are forced by the remaining n-2 coordinates
      rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩
      rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
      have hne_pair : (i₁, j₁) ≠ (i₂, j₂) := fun h => hpq (Subtype.ext h)
      -- Helper: given a ≠ b and c ≠ d with {a, b} ≠ {c, d} (actually ordered (a,b)≠(c,d) with a<b, c<d):
      -- If j₁ ≠ j₂: pick u = j₁, v = j₂! Wait: what if j₁ = i₂? Then d j₁ = d i₁ and d j₂ = d i₂ = d j₁ = d i₁!
      -- Even cleaner: express the set of valid d via a bijection with ({k // k ≠ u ∧ k ≠ v} → Fin n)!
      have htwo : ∃ u v : Fin n, u ≠ v ∧
          ∃ e : {d : Fin n → Fin n // d i₁ = d j₁ ∧ d i₂ = d j₂} ≃ ({k : Fin n // k ≠ u ∧ k ≠ v} → Fin n), True := by
        by_cases hj : j₁ = j₂
        · -- Then i₁ ≠ i₂, and i₁ ≠ j₁, i₂ ≠ j₁; pick u = i₁, v = i₂ (both forced to equal d j₁!)
          subst hj
          have hi : i₁ ≠ i₂ := fun h => hne_pair (by rw [h])
          refine ⟨i₁, i₂, hi,
            { toFun := fun d k => d.1 k.1
              invFun := fun f =>
                ⟨fun k => if hk1 : k = i₁ then f ⟨j₁, hij₁.ne', hij₂.ne'⟩
                          else if hk2 : k = i₂ then f ⟨j₁, hij₁.ne', hij₂.ne'⟩
                          else f ⟨k, hk1, hk2⟩,
                 by simp [hij₁.ne, hij₂.ne, hi.symm]⟩
              left_inv := fun ⟨d, hd1, hd2⟩ => by
                apply Subtype.ext; ext k
                by_cases hk1 : k = i₁
                · subst hk1; simp [hd1]
                · by_cases hk2 : k = i₂
                  · subst hk2; simp [hk1, hd2]
                  · simp [hk1, hk2]
              right_inv := fun f => by ext ⟨k, hk1, hk2⟩; simp [hk1, hk2] }, trivial⟩
        · -- j₁ ≠ j₂. Subcase: j₁ = i₂ or j₂ = i₁ or neither!
          by_cases h12 : j₁ = i₂
          · subst h12
            -- d i₁ = d j₁ = d j₂; i₁ < j₁ < j₂ so all 3 distinct; pick u = j₁, v = j₂
            have h13 : i₁ < j₂ := lt_trans hij₁ hij₂
            refine ⟨j₁, j₂, hij₂.ne,
              { toFun := fun d k => d.1 k.1
                invFun := fun f =>
                  ⟨fun k => if hk1 : k = j₁ then f ⟨i₁, hij₁.ne, h13.ne⟩
                            else if hk2 : k = j₂ then f ⟨i₁, hij₁.ne, h13.ne⟩
                            else f ⟨k, hk1, hk2⟩,
                   by simp [hij₁.ne, hij₂.ne, h13.ne]⟩
                left_inv := fun ⟨d, hd1, hd2⟩ => by
                  apply Subtype.ext; ext k
                  by_cases hk1 : k = j₁
                  · subst hk1; simp [hd1]
                  · by_cases hk2 : k = j₂
                    · subst hk2; simp [hk1, hd1.trans hd2]
                    · simp [hk1, hk2]
                right_inv := fun f => by ext ⟨k, hk1, hk2⟩; simp [hk1, hk2] }, trivial⟩
          · by_cases h21 : j₂ = i₁
            · subst h21
              have h23 : i₂ < j₁ := lt_trans hij₂ hij₁
              refine ⟨j₂, j₁, hij₁.ne,
                { toFun := fun d k => d.1 k.1
                  invFun := fun f =>
                    ⟨fun k => if hk1 : k = j₂ then f ⟨i₂, hij₂.ne, h23.ne⟩
                              else if hk2 : k = j₁ then f ⟨i₂, hij₂.ne, h23.ne⟩
                              else f ⟨k, hk1, hk2⟩,
                     by simp [hij₁.ne, hij₂.ne, h23.ne]⟩
                  left_inv := fun ⟨d, hd1, hd2⟩ => by
                    apply Subtype.ext; ext k
                    by_cases hk1 : k = j₂
                    · subst hk1; simp [hd2]
                    · by_cases hk2 : k = j₁
                      · subst hk2; simp [hk1, hd2.trans hd1]
                      · simp [hk1, hk2]
                  right_inv := fun f => by ext ⟨k, hk1, hk2⟩; simp [hk1, hk2] }, trivial⟩
            · -- Neither j₁ = i₂ nor j₂ = i₁, and j₁ ≠ j₂: so i₁ ∉ {j₁, j₂} and i₂ ∉ {j₁, j₂}!
              refine ⟨j₁, j₂, hj,
                { toFun := fun d k => d.1 k.1
                  invFun := fun f =>
                    ⟨fun k => if hk1 : k = j₁ then f ⟨i₁, hij₁.ne, Ne.symm h21⟩
                              else if hk2 : k = j₂ then f ⟨i₂, Ne.symm h12, hij₂.ne⟩
                              else f ⟨k, hk1, hk2⟩,
                     by simp [hij₁.ne, hij₂.ne, Ne.symm hj, Ne.symm h12, Ne.symm h21]⟩
                  left_inv := fun ⟨d, hd1, hd2⟩ => by
                    apply Subtype.ext; ext k
                    by_cases hk1 : k = j₁
                    · subst hk1; simp [hd1]
                    · by_cases hk2 : k = j₂
                      · subst hk2; simp [hk1, hd2]
                      · simp [hk1, hk2]
                  right_inv := fun f => by ext ⟨k, hk1, hk2⟩; simp [hk1, hk2] }, trivial⟩
      obtain ⟨u, v, huv, e, _⟩ := htwo
      have hcard_sub : Fintype.card {k : Fin n // k ≠ u ∧ k ≠ v} = n - 2 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun k : Fin n => k ≠ u ∧ k ≠ v) = (Finset.univ.erase u).erase v := by
          ext k; simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        omega
      have hcard : (Finset.univ.filter fun d : Fin n → Fin n => d i₁ = d j₁ ∧ d i₂ = d j₂).card = n ^ (n - 2) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hcard_sub]
      exact_mod_cast hcard
  simp_rw [hcount]
  have hinner : ∀ p : Pairs n,
      (∑ q : Pairs n, if p = q then (n : ℝ) ^ (n - 1) else (n : ℝ) ^ (n - 2)) =
      (n : ℝ) ^ (n - 1) + ((Fintype.card (Pairs n) : ℝ) - 1) * (n : ℝ) ^ (n - 2) := by
    intro p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [ite_true]
    have hrest : ∑ q ∈ Finset.univ.erase p, (if p = q then (n : ℝ) ^ (n - 1) else (n : ℝ) ^ (n - 2)) =
        ((Fintype.card (Pairs n) - 1 : ℕ) : ℝ) * (n : ℝ) ^ (n - 2) := by
      have hcongr : ∀ q ∈ Finset.univ.erase p,
          (if p = q then (n : ℝ) ^ (n - 1) else (n : ℝ) ^ (n - 2)) = (n : ℝ) ^ (n - 2) := by
        intro q hq; simp [Ne.symm (Finset.ne_of_mem_erase hq)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ, nsmul_eq_mul]
    rw [hrest]
    have hpos : 1 ≤ Fintype.card (Pairs n) := by
      have h2 := card_pairs_mul_two n
      have : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
      omega
    rw [Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp [hpos.ne']; ring
  have h3 : -x - 2 * x ^ 2 ≤ -x / (1 - x) := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg x]
  linarith

private lemma tendsto_factor1 :
    Tendsto (fun n : ℕ => ((1 - 4 / (n : ℝ) ^ 2) ^ (Fintype.card (Pairs n))))
      atTop (𝓝 (Real.exp (-2))) := by
  have hlog : Tendsto (fun n : ℕ => (Fintype.card (Pairs n) : ℝ) * Real.log (1 - 4 / (n : ℝ) ^ 2))
      atTop (𝓝 (-2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => -2 + 2 / (n : ℝ) - 16 / (n : ℝ) ^ 2)
      (h := fun n : ℕ => -2 + 2 / (n : ℝ)) ?_ ?_ ?_ ?_
    · have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (16 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds.add h1).sub h2
    · have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add h1
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hx0 : 0 ≤ 4 / (n : ℝ) ^ 2 := by positivity
      have hx1 : 4 / (n : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (sq_pos_of_pos hn0)]; nlinarith
      have hbd := (log_one_sub_bounds hx0 hx1).1
      have hM : (Fintype.card (Pairs n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hnat := card_pairs_mul_two n
        have hR : (2 : ℝ) * Fintype.card (Pairs n) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
        linarith
      rw [hM]
      have hmul := mul_le_mul_of_nonneg_left hbd (show 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 by nlinarith)
      have halg : (n : ℝ) * ((n : ℝ) - 1) / 2 * (-(4 / (n : ℝ) ^ 2) - 2 * (4 / (n : ℝ) ^ 2) ^ 2) =
          -2 + 2 / (n : ℝ) - 16 / (n : ℝ) ^ 2 + 16 / (n : ℝ) ^ 3 := by
        field_simp [hn0.ne']; ring
      have hpos3 : 0 ≤ 16 / (n : ℝ) ^ 3 := by positivity
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hx0 : 0 ≤ 4 / (n : ℝ) ^ 2 := by positivity
      have hx1 : 4 / (n : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (sq_pos_of_pos hn0)]; nlinarith
      have hbd := (log_one_sub_bounds hx0 hx1).2
      have hM : (Fintype.card (Pairs n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hnat := card_pairs_mul_two n
        have hR : (2 : ℝ) * Fintype.card (Pairs n) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
        linarith
      rw [hM]
      have hmul := mul_le_mul_of_nonneg_left hbd (show 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 by nlinarith)
      have halg : (n : ℝ) * ((n : ℝ) - 1) / 2 * (-(4 / (n : ℝ) ^ 2)) = -2 + 2 / (n : ℝ) := by
        field_simp [hn0.ne']; ring
      linarith
  have hexp := (Real.continuous_exp.tendsto (-2)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : 0 < 1 - 4 / (n : ℝ) ^ 2 := by
    have : 4 / (n : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (sq_pos_of_pos hn0)]; nlinarith
    linarith
  change Real.exp ((Fintype.card (Pairs n) : ℝ) * Real.log (1 - 4 / (n : ℝ) ^ 2)) = _
  rw [← Real.log_pow, Real.exp_log (pow_pos hpos _)]

private noncomputable def avgFactor (n : ℕ) : ℝ :=
  ((n : ℝ) ^ n)⁻¹ * ∑ d : Fin n → Fin n, (((n : ℝ) - 1) / ((n : ℝ) + 2)) ^ (eqPairs d)

private lemma tendsto_avgFactor :
    Tendsto avgFactor atTop (𝓝 (Real.exp (-(3 / 2)))) := by
  let r : ℕ → ℝ := fun n => ((n : ℝ) - 1) / ((n : ℝ) + 2)
  let δ : ℕ → ℝ := fun n => Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))
  have hr_eq : ∀ n : ℕ, 1 ≤ n → r n = 1 - 3 / ((n : ℝ) + 2) := by
    intro n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    dsimp only [r]; field_simp [hpos.ne']; ring
  have hlog_r : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / 2 * Real.log (r n)) atTop (𝓝 (-(3 / 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => -(3 / 2) + 9 / (2 * ((n : ℝ) + 2)) - 9 / ((n : ℝ) + 2))
      (h := fun n : ℕ => -(3 / 2) + 9 / (2 * ((n : ℝ) + 2))) ?_ ?_ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ => (9 : ℝ) / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (h0.const_mul_atTop two_pos)
      have h2 : Tendsto (fun n : ℕ => (9 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h0
      simpa using (tendsto_const_nhds.add h1).sub h2
    · have h0 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ => (9 : ℝ) / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (h0.const_mul_atTop two_pos)
      simpa using tendsto_const_nhds.add h1
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hd : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      have hx0 : 0 ≤ 3 / ((n : ℝ) + 2) := by positivity
      have hx1 : 3 / ((n : ℝ) + 2) ≤ 1 / 2 := by rw [div_le_iff₀ hd]; linarith
      rw [hr_eq n (by omega)]
      have hbd := (log_one_sub_bounds hx0 hx1).1
      have hmul := mul_le_mul_of_nonneg_left hbd (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith)
      have halg : ((n : ℝ) - 1) / 2 * (-(3 / ((n : ℝ) + 2)) - 2 * (3 / ((n : ℝ) + 2)) ^ 2) =
          -(3 / 2) + 9 / (2 * ((n : ℝ) + 2)) - 9 * ((n : ℝ) - 1) / ((n : ℝ) + 2) ^ 2 := by
        field_simp [hd.ne']; ring
      have hcmp : 9 * ((n : ℝ) - 1) / ((n : ℝ) + 2) ^ 2 ≤ 9 / ((n : ℝ) + 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hd) hd]; nlinarith
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hd : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      have hx0 : 0 ≤ 3 / ((n : ℝ) + 2) := by positivity
      have hx1 : 3 / ((n : ℝ) + 2) ≤ 1 / 2 := by rw [div_le_iff₀ hd]; linarith
      rw [hr_eq n (by omega)]
      have hbd := (log_one_sub_bounds hx0 hx1).2
      have hmul := mul_le_mul_of_nonneg_left hbd (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith)
      have halg : ((n : ℝ) - 1) / 2 * (-(3 / ((n : ℝ) + 2))) = -(3 / 2) + 9 / (2 * ((n : ℝ) + 2)) := by
        field_simp [hd.ne']; ring
      linarith
  have hδ_log : Tendsto (fun n : ℕ => δ n * Real.log (r n)) atTop (𝓝 0) := by
    have hinv_q : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => -6 * (1 / Real.sqrt (Real.sqrt (n : ℝ))))
      (h := fun _ => (0 : ℝ)) (by simpa using hinv_q.const_mul (-6)) tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hd : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      have hx0 : 0 ≤ 3 / ((n : ℝ) + 2) := by positivity
      have hx1 : 3 / ((n : ℝ) + 2) ≤ 1 / 2 := by rw [div_le_iff₀ hd]; linarith
      rw [hr_eq n (by omega)]
      have hbd := (log_one_sub_bounds hx0 hx1).1
      have hlog_ge : -6 / (n : ℝ) ≤ Real.log (1 - 3 / ((n : ℝ) + 2)) := by
        have h1 : 3 / ((n : ℝ) + 2) + 2 * (3 / ((n : ℝ) + 2)) ^ 2 ≤ 6 / (n : ℝ) := by
          have ha1 : 3 / ((n : ℝ) + 2) ≤ 3 / (n : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
          have ha2 : 2 * (3 / ((n : ℝ) + 2)) ^ 2 ≤ 3 / (n : ℝ) := by
            rw [div_pow, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hd) (by linarith)]
            nlinarith
          have h6 : 3 / (n : ℝ) + 3 / (n : ℝ) = 6 / (n : ℝ) := by ring
          linarith
        have hneg : -6 / (n : ℝ) = -(6 / (n : ℝ)) := by ring
        linarith
      have hδ_nn : 0 ≤ δ n := by dsimp only [δ]; positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hδ_nn
      have hδ_div : δ n / (n : ℝ) = 1 / Real.sqrt (Real.sqrt (n : ℝ)) := by
        have hs1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hs2 : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hs1
        have hsq1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
        have hsq2 : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt hs1.le
        dsimp only [δ]
        rw [div_eq_div_iff (by linarith) hs2.ne']
        nlinarith
      have heq : δ n * (-6 / (n : ℝ)) = -6 * (1 / Real.sqrt (Real.sqrt (n : ℝ))) := by
        rw [← hδ_div]; ring
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hr1 : r n ≤ 1 := by
        dsimp only [r]; rw [div_le_one (by linarith)]; linarith
      have hr0 : 0 < r n := by dsimp only [r]; exact div_pos (by linarith) (by linarith)
      have hln : Real.log (r n) ≤ 0 := Real.log_nonpos hr0.le hr1
      exact mul_nonpos_of_nonneg_of_nonpos (by dsimp only [δ]; positivity) hln
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => Real.exp (((n : ℝ) - 1) / 2 * Real.log (r n)))
    (h := fun n : ℕ => Real.exp ((((n : ℝ) - 1) / 2 - δ n) * Real.log (r n)) + 1 / (2 * Real.sqrt (n : ℝ)))
    ((Real.continuous_exp.tendsto _).comp hlog_r) ?_ ?_ ?_
  · have hsub : Tendsto (fun n : ℕ => (((n : ℝ) - 1) / 2 - δ n) * Real.log (r n)) atTop (𝓝 (-(3 / 2))) := by
      have h1 : ∀ n : ℕ, (((n : ℝ) - 1) / 2 - δ n) * Real.log (r n) =
          ((n : ℝ) - 1) / 2 * Real.log (r n) - δ n * Real.log (r n) := fun _ => by ring
      simp_rw [h1]
      simpa using hlog_r.sub hδ_log
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
    simpa using ((Real.continuous_exp.tendsto _).comp hsub).add h2
  · -- Lower bound via Jensen's inequality on convex x ↦ exp(x * log(r n))
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hr0 : 0 < r n := by dsimp only [r]; exact div_pos (by linarith) (by linarith)
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (x * Real.log (r n))) := by
      have hc := convexOn_exp
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have hlin : (a * x + b * y) * Real.log (r n) = a * (x * Real.log (r n)) + b * (y * Real.log (r n)) := by ring
      rw [hlin]
      exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hw_sum : ∑ _d : Fin n → Fin n, ((n : ℝ) ^ n)⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      exact mul_inv_cancel₀ (pow_ne_zero n hn0.ne')
    have hj := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin n → Fin n => ((n : ℝ) ^ n)⁻¹)
      (p := fun d : Fin n → Fin n => (eqPairs d : ℝ))
      (fun _ _ => by positivity) hw_sum (fun _ _ => Set.mem_univ _)
    have hmean : ∑ d : Fin n → Fin n, ((n : ℝ) ^ n)⁻¹ * (eqPairs d : ℝ) = ((n : ℝ) - 1) / 2 := by
      rw [← Finset.mul_sum, sum_eqPairs n (by omega)]
      have hM : (Fintype.card (Pairs n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hnat := card_pairs_mul_two n
        have hR : (2 : ℝ) * Fintype.card (Pairs n) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
        linarith
      rw [hM]
      have hpow : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
        calc (n : ℝ) ^ n = (n : ℝ) ^ ((n - 1) + 1) := by congr 1; omega
          _ = (n : ℝ) * (n : ℝ) ^ (n - 1) := pow_succ' _ _
      rw [hpow]
      field_simp [hn0.ne', (pow_pos hn0 (n - 1)).ne']
    have hrhs_eq : ∑ d : Fin n → Fin n, ((n : ℝ) ^ n)⁻¹ * Real.exp ((eqPairs d : ℝ) * Real.log (r n)) =
        avgFactor n := by
      unfold avgFactor
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      rw [← Real.log_pow, Real.exp_log (pow_pos hr0 _)]
    simp only [smul_eq_mul] at hj
    rw [hmean, hrhs_eq] at hj
    exact hj
  · -- Upper bound via Chebyshev's inequality
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hr0 : 0 < r n := by dsimp only [r]; exact div_pos (by linarith) (by linarith)
    have hr1 : r n ≤ 1 := by dsimp only [r]; rw [div_le_one (by linarith)]; linarith
    have hln : Real.log (r n) ≤ 0 := Real.log_nonpos hr0.le hr1
    set μ := ((n : ℝ) - 1) / 2
    have hδ_pos : 0 < δ n := by dsimp only [δ]; positivity
    have hδ_sq : (δ n) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      dsimp only [δ]
      rw [mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hmean : ((n : ℝ) ^ n)⁻¹ * ∑ d : Fin n → Fin n, (eqPairs d : ℝ) = μ := by
      rw [sum_eqPairs n (by omega)]
      have hM : (Fintype.card (Pairs n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hnat := card_pairs_mul_two n
        have hR : (2 : ℝ) * Fintype.card (Pairs n) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
        linarith
      rw [hM]
      have hpow : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
        calc (n : ℝ) ^ n = (n : ℝ) ^ ((n - 1) + 1) := by congr 1; omega
          _ = (n : ℝ) * (n : ℝ) ^ (n - 1) := pow_succ' _ _
      rw [hpow]
      dsimp only [μ]; field_simp [hn0.ne', (pow_pos hn0 (n - 1)).ne']
    have hvar : ((n : ℝ) ^ n)⁻¹ * ∑ d : Fin n → Fin n, ((eqPairs d : ℝ) - μ) ^ 2 ≤ (n : ℝ) / 2 := by
      have hexp : ∑ d : Fin n → Fin n, ((eqPairs d : ℝ) - μ) ^ 2 =
          (∑ d : Fin n → Fin n, (eqPairs d : ℝ) ^ 2) -
          2 * μ * (∑ d : Fin n → Fin n, (eqPairs d : ℝ)) +
          (n : ℝ) ^ n * μ ^ 2 := by
        have h1 : ∀ d : Fin n → Fin n, ((eqPairs d : ℝ) - μ) ^ 2 =
            (eqPairs d : ℝ) ^ 2 - 2 * μ * (eqPairs d : ℝ) + μ ^ 2 := fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
      rw [hexp, sum_eqPairs_sq n (by omega), sum_eqPairs n (by omega)]
      have hM : (Fintype.card (Pairs n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hnat := card_pairs_mul_two n
        have hR : (2 : ℝ) * Fintype.card (Pairs n) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
        linarith
      have hpow1 : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
        calc (n : ℝ) ^ n = (n : ℝ) ^ ((n - 1) + 1) := by congr 1; omega
          _ = (n : ℝ) * (n : ℝ) ^ (n - 1) := pow_succ' _ _
      have hpow2 : (n : ℝ) ^ (n - 1) = (n : ℝ) * (n : ℝ) ^ (n - 2) := by
        calc (n : ℝ) ^ (n - 1) = (n : ℝ) ^ ((n - 2) + 1) := by congr 1; omega
          _ = (n : ℝ) * (n : ℝ) ^ (n - 2) := pow_succ' _ _
      have hval : ((n : ℝ) ^ n)⁻¹ *
          ((Fintype.card (Pairs n) : ℝ) * (n : ℝ) ^ (n - 1) +
            ((Fintype.card (Pairs n) : ℝ) ^ 2 - (Fintype.card (Pairs n) : ℝ)) * (n : ℝ) ^ (n - 2) -
            2 * μ * ((Fintype.card (Pairs n) : ℝ) * (n : ℝ) ^ (n - 1)) +
            (n : ℝ) ^ n * μ ^ 2) = ((n : ℝ) - 1) / 2 * (1 - 1 / (n : ℝ)) := by
        rw [hM, hpow1, hpow2]; dsimp only [μ]
        field_simp [hn0.ne', (pow_pos hn0 (n - 2)).ne']
        ring
      rw [hval]
      have : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [div_nonneg zero_le_one hn0.le]
      nlinarith
    -- Pointwise bound: r^c ≤ exp((μ - δ) * log r) + ((c - μ)^2 / δ^2)
    have hpt : ∀ d : Fin n → Fin n,
        (r n) ^ (eqPairs d) ≤
        Real.exp ((μ - δ n) * Real.log (r n)) + ((eqPairs d : ℝ) - μ) ^ 2 / (δ n) ^ 2 := by
      intro d
      by_cases hgood : μ - δ n ≤ (eqPairs d : ℝ)
      · have h1 : (r n) ^ (eqPairs d) = Real.exp ((eqPairs d : ℝ) * Real.log (r n)) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hr0 _)]
        rw [h1]
        have h2 : Real.exp ((eqPairs d : ℝ) * Real.log (r n)) ≤ Real.exp ((μ - δ n) * Real.log (r n)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hgood hln)
        have h3 : 0 ≤ ((eqPairs d : ℝ) - μ) ^ 2 / (δ n) ^ 2 := by positivity
        linarith
      · push Not at hgood
        have h1 : (r n) ^ (eqPairs d) ≤ 1 := pow_le_one₀ hr0.le hr1
        have h2 : 1 ≤ ((eqPairs d : ℝ) - μ) ^ 2 / (δ n) ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hδ_pos)]
          nlinarith
        have h3 : 0 ≤ Real.exp ((μ - δ n) * Real.log (r n)) := (Real.exp_pos _).le
        linarith
    unfold avgFactor
    calc ((n : ℝ) ^ n)⁻¹ * ∑ d : Fin n → Fin n, (r n) ^ (eqPairs d)
        ≤ ((n : ℝ) ^ n)⁻¹ * ∑ d : Fin n → Fin n,
            (Real.exp ((μ - δ n) * Real.log (r n)) + ((eqPairs d : ℝ) - μ) ^ 2 / (δ n) ^ 2) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hpt d) (by positivity)
      _ = Real.exp ((μ - δ n) * Real.log (r n)) +
            (((n : ℝ) ^ n)⁻¹ * ∑ d : Fin n → Fin n, ((eqPairs d : ℝ) - μ) ^ 2) / (δ n) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_add, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero n hn0.ne'), one_mul, ← Finset.sum_div, mul_div_assoc]
      _ ≤ Real.exp ((μ - δ n) * Real.log (r n)) + ((n : ℝ) / 2) / (δ n) ^ 2 := by
          gcongr
      _ = Real.exp ((μ - δ n) * Real.log (r n)) + 1 / (2 * Real.sqrt (n : ℝ)) := by
          rw [hδ_sq]
          have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
          field_simp [hn0.ne', hsq.ne']

end OMA.P_mo_320091

theorem OMA.solution : type_of% @OMA.S_mo_320091.main := by
  have hprod : Filter.Tendsto
      (fun n : ℕ => ((1 - 4 / (n : ℝ) ^ 2) ^ (Fintype.card (OMA.P_mo_320091.Pairs n))) *
        OMA.P_mo_320091.avgFactor n)
      Filter.atTop (nhds (Real.exp (-2) * Real.exp (-(3 / 2)))) :=
    OMA.P_mo_320091.tendsto_factor1.mul OMA.P_mo_320091.tendsto_avgFactor
  have hexp_eq : Real.exp (-2) * Real.exp (-(3 / 2)) = Real.exp (-(7 / 2)) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hexp_eq] at hprod
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hprod
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have htot : (Nat.card {T : OMA.S_mo_320091.Table n // OMA.S_mo_320091.Deficient 2 T} : ℝ) +
      (Nat.card {T : OMA.S_mo_320091.Table n // ¬ OMA.S_mo_320091.Deficient 2 T} : ℝ) =
      (Nat.card (OMA.S_mo_320091.Table n) : ℝ) := by
    classical
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (OMA.S_mo_320091.Table n)))
      (p := OMA.S_mo_320091.Deficient 2)
  have hcard_all : (Nat.card (OMA.S_mo_320091.Table n) : ℝ) = (n : ℝ) ^ (n * n) := by
    rw [Nat.card_eq_fintype_card]
    simp [OMA.S_mo_320091.Table, Fintype.card_fun, Fintype.card_fin, pow_mul]
  have hcard_not :
      (Nat.card {T : OMA.S_mo_320091.Table n // ¬ OMA.S_mo_320091.Deficient 2 T} : ℝ) / (n : ℝ) ^ (n * n) =
      (1 - 4 / (n : ℝ) ^ 2) ^ (Fintype.card (OMA.P_mo_320091.Pairs n)) * OMA.P_mo_320091.avgFactor n := by
    rw [OMA.P_mo_320091.card_not_deficient2, Nat.cast_sum]
    have hprod_d : ∀ d : Fin n → Fin n,
        ((∏ p : OMA.P_mo_320091.Pairs n, OMA.P_mo_320091.goodCount n (d p.1.1) (d p.1.2) : ℕ) : ℝ) =
        (((n : ℝ) - 2) * ((n : ℝ) + 2)) ^ (Fintype.card (OMA.P_mo_320091.Pairs n)) *
          (((n : ℝ) - 1) / ((n : ℝ) + 2)) ^ (OMA.P_mo_320091.eqPairs d) := by
      intro d
      rw [Nat.cast_prod]
      have hterm : ∀ p : OMA.P_mo_320091.Pairs n,
          (OMA.P_mo_320091.goodCount n (d p.1.1) (d p.1.2) : ℝ) =
          (((n : ℝ) - 2) * ((n : ℝ) + 2)) *
            (if d p.1.1 = d p.1.2 then ((n : ℝ) - 1) / ((n : ℝ) + 2) else 1) := by
        intro p
        by_cases h : d p.1.1 = d p.1.2
        · rw [h, if_pos rfl, OMA.P_mo_320091.goodCount_eq_same]
          have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
          have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; simp
          push_cast; rw [hsub1, hsub2]
          field_simp [show (n : ℝ) + 2 ≠ 0 by linarith]
        · rw [if_neg h, mul_one, OMA.P_mo_320091.goodCount_eq_diff h (by omega)]
          have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; simp
          push_cast; rw [hsub2]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [← mul_pow]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    simp_rw [hprod_d, ← Finset.mul_sum]
    unfold OMA.P_mo_320091.avgFactor
    have h2M : 2 * Fintype.card (OMA.P_mo_320091.Pairs n) + n = n * n := by
      have h1 := OMA.P_mo_320091.card_pairs_mul_two n
      have h2 : n * (n - 1) + n = n * n := by
        cases n with
        | zero => simp
        | succ k => simp; ring
      omega
    have hpow_split : (n : ℝ) ^ (n * n) = ((n : ℝ) ^ 2) ^ (Fintype.card (OMA.P_mo_320091.Pairs n)) * (n : ℝ) ^ n := by
      rw [← pow_mul, ← pow_add, h2M]
    have hbase : (((n : ℝ) - 2) * ((n : ℝ) + 2)) / (n : ℝ) ^ 2 = 1 - 4 / (n : ℝ) ^ 2 := by
      field_simp [hn0.ne']; ring
    rw [hpow_split, ← hbase, div_pow]
    have hp1 : ((n : ℝ) ^ 2) ^ Fintype.card (OMA.P_mo_320091.Pairs n) ≠ 0 := by positivity
    have hp2 : (n : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hp1, hp2]
  have hne : (Nat.card (OMA.S_mo_320091.Table n) : ℝ) ≠ 0 := by
    rw [hcard_all]; positivity
  rw [← hcard_not, ← hcard_all]
  field_simp [hne]
  linarith
