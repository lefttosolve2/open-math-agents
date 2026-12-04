import OMAStatements.S_mo_254756
import Mathlib

open Equiv Equiv.Perm OMA.S_mo_254756

lemma aux_pow {α : Type*} (f : Perm α) (x : α) (n : ℕ) :
    Quot.mk (fun x y => y = f x) x = Quot.mk _ ((f ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply]; exact ih.trans (Quot.sound rfl)

lemma aux_card {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycleCount σ = Nat.card (Quot (fun x y : α => y = σ x)) := by
  let F : α → σ.cycleFactorsFinset ⊕ (σ.supportᶜ : Finset α) := fun x =>
    if h : x ∈ σ.support then .inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.2 h⟩
    else .inr ⟨x, Finset.mem_compl.2 h⟩
  have hF : ∀ x y, y = σ x → F x = F y := by
    rintro x _ rfl
    by_cases h : x ∈ σ.support
    · simp only [F, dif_pos h, dif_pos (apply_mem_support.2 h), cycleOf_self_apply]
    · rw [notMem_support.1 h]
  have hb : Function.Bijective (Quot.lift F hF) := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ (e : F x = F y)
      by_cases hx : x ∈ σ.support <;> by_cases hy : y ∈ σ.support <;> simp only [F] at e
      · rw [dif_pos hx, dif_pos hy] at e
        have e' : σ.cycleOf x = σ.cycleOf y := congrArg Subtype.val (Sum.inl.inj e)
        have h := mem_support_cycleOf_iff.2 ⟨SameCycle.refl σ y, hy⟩
        rw [← e'] at h
        obtain ⟨n, hn⟩ := (mem_support_cycleOf_iff.1 h).1.exists_nat_pow_eq
        rw [← hn]; exact aux_pow σ x n
      · rw [dif_pos hx, dif_neg hy] at e; cases e
      · rw [dif_neg hx, dif_pos hy] at e; cases e
      · rw [dif_neg hx, dif_neg hy] at e
        exact congrArg (Quot.mk _) (congrArg Subtype.val (Sum.inr.inj e))
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty
          (mt support_eq_empty_iff.1 (mem_cycleFactorsFinset_iff.1 hc).1.ne_one)
        have h : x ∈ σ.support := mem_cycleFactorsFinset_support_le hc hx
        refine ⟨Quot.mk _ x, ?_⟩
        change F x = _
        simp only [F]
        rw [dif_pos h]; exact congrArg Sum.inl (Subtype.ext (cycle_is_cycleOf hx hc).symm)
      · exact ⟨Quot.mk _ x, dif_neg (Finset.mem_compl.1 hx)⟩
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe, Finset.card_compl]
  simp [cycleCount, parts_partition, cycleType_def]

lemma aux_qle {α : Type*} [Finite α] (R S : α → α → Prop) (a b : α)
    (h : ∀ T : α → α → Prop, (∀ x y, S x y → T x y) → T a b →
      ∀ x y, R x y → Quot.mk T x = Quot.mk T y) :
    Nat.card (Quot S) ≤ Nat.card (Quot R) + 1 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : α → α → Prop, T = fun x y => S x y ∨ x = a ∧ y = b := ⟨_, rfl⟩
  have hS : ∀ x y, S x y → T x y := fun x y s => by rw [hT]; exact Or.inl s
  have hab : T a b := by rw [hT]; exact Or.inr ⟨rfl, rfl⟩
  let ι : Quot S → Quot T := Quot.lift (Quot.mk T) fun x y s => Quot.sound (hS x y s)
  let G : Quot T → Quot S := Quot.lift
    (fun x => if Quot.mk S x = Quot.mk S a then Quot.mk S b else Quot.mk S x) (fun x y t => by
      rw [hT] at t; rcases t with s | ⟨rfl, rfl⟩
      · simp only [Quot.sound s]
      · simp)
  have hG : ∀ q, q ≠ Quot.mk S a → G (ι q) = q := by rintro ⟨x⟩ hx; exact if_neg hx
  have hH : Function.Injective fun q => if q = Quot.mk S a then none else some (ι q) := by
    intro p q e; dsimp only at e
    by_cases hp : p = Quot.mk S a <;> by_cases hq : q = Quot.mk S a
    · rw [hp, hq]
    · simp [hp, hq] at e
    · simp [hp, hq] at e
    · rw [if_neg hp, if_neg hq] at e; rw [← hG p hp, ← hG q hq, Option.some.inj e]
  have h1 : Nat.card (Quot T) ≤ Nat.card (Quot R) :=
    Nat.card_le_card_of_surjective (Quot.lift (Quot.mk T) (h T hS hab))
      (by rintro ⟨x⟩; exact ⟨Quot.mk _ x, rfl⟩)
  have h2 := Nat.card_le_card_of_injective _ hH
  rw [Finite.card_option] at h2; omega

lemma aux_merge {α : Type*} [Finite α] [DecidableEq α] (g f : Perm α) (a b : α)
    (hf : ∀ x, f x = swap a b (g x))
    (hab : Quot.mk (fun x y => y = g x) a ≠ Quot.mk _ b) :
    Nat.card (Quot (fun x y => y = f x)) < Nat.card (Quot (fun x y => y = g x)) := by
  have key : Quot.mk (fun x y => y = f x) a = Quot.mk _ b := by
    have ex : ∃ m, 0 < m ∧ (g ^ m) a = a :=
      ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; rfl⟩
    have hj : ∀ j < Nat.find ex, (f ^ j) a = (g ^ j) a := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have h1 : (g ^ (j+1)) a ≠ a := fun e => Nat.find_min ex hj ⟨j.succ_pos, e⟩
        have h2 : (g ^ (j+1)) a ≠ b := fun e =>
          hab ((aux_pow g a (j+1)).trans (congrArg _ e))
        rw [pow_succ', mul_apply, ih (by omega), hf, ← mul_apply g, ← pow_succ',
          swap_apply_of_ne_of_ne h1 h2]
    obtain ⟨hm, hma⟩ := Nat.find_spec ex
    obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := ⟨Nat.find ex - 1, by omega⟩
    have : (f ^ (k+1)) a = b := by
      rw [pow_succ', mul_apply, hj k (by omega), hf, ← mul_apply g, ← pow_succ', ← hk, hma,
        swap_apply_left]
    exact (aux_pow f a (k+1)).trans (congrArg _ this)
  have h : ∀ x y, y = g x → Quot.mk (fun x y => y = f x) x = Quot.mk _ y := by
    rintro x _ rfl
    have h0 : Quot.mk (fun x y => y = f x) x = Quot.mk (fun x y => y = f x) (f x) :=
      Quot.sound rfl
    refine h0.trans ?_
    rw [hf x, swap_apply_def]; split_ifs with h1 h2
    · rw [h1]; exact key.symm
    · rw [h2]; exact key
    · rfl
  have hs : Function.Surjective (Quot.lift (Quot.mk fun x y => y = f x) h) := by
    rintro ⟨x⟩; exact ⟨Quot.mk _ x, rfl⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ hs) fun e => ?_
  obtain ⟨E⟩ := Finite.card_eq.1 e.symm
  have hi := (Finite.injective_iff_surjective_of_equiv E).2 hs
  exact hab (@hi (Quot.mk _ a) (Quot.mk _ b) key)

lemma aux_euler {α : Type*} [Fintype α] [DecidableEq α] (τ σ : Perm α) :
    cycleCount σ + cycleCount τ + cycleCount (σ * τ) ≤
      Fintype.card α + 2 * orbitCount σ τ := by
  induction hn : σ.support.card using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
  by_cases h1 : σ = 1
  · subst h1
    have h2 : cycleCount (1 : Perm α) = Fintype.card α := by simp [cycleCount, parts_partition]
    have h3 : cycleCount τ ≤ orbitCount 1 τ := by
      rw [aux_card]
      have h : ∀ x y : α, y = (1 : Perm α) x ∨ y = τ x →
          Quot.mk (fun x y => y = τ x) x = Quot.mk _ y := by
        rintro x y (rfl | h)
        · rfl
        · exact Quot.sound h
      exact Nat.card_le_card_of_surjective (Quot.lift _ h)
        (by rintro ⟨x⟩; exact ⟨Quot.mk _ x, rfl⟩)
    rw [one_mul]; omega
  · obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := not_forall.1 fun h => h1 (Equiv.ext h)
    obtain ⟨s, hs⟩ : ∃ s, s = swap a (σ a) * σ := ⟨_, rfl⟩
    have hσ : ∀ x, σ x = swap a (σ a) (s x) := fun x => by rw [hs, mul_apply, swap_apply_self]
    have hs' : ∀ x, s x = swap a (σ a) (σ x) := fun x => by rw [hs, mul_apply]
    have hlt : s.support.card < n := by rw [hs, ← hn]; exact card_support_swap_mul ha
    have IH := ih _ hlt s rfl
    have hsa : s a = a := by rw [hs', swap_apply_right]
    have c1 : cycleCount σ < cycleCount s := by
      rw [aux_card, aux_card]
      refine aux_merge s σ a (σ a) hσ fun e => ?_
      have hI : ∀ x y, y = s x → (x = a) = (y = a) := by
        rintro x _ rfl
        exact propext ⟨fun h => by rw [h, hsa], fun h => s.injective (h.trans hsa.symm)⟩
      exact ha ((congrArg (Quot.lift (fun x => x = a) hI) e).mp rfl)
    have hsw : ∀ (R : α → α → Prop), Quot.mk R a = Quot.mk R (σ a) →
        ∀ z, Quot.mk R (swap a (σ a) z) = Quot.mk R z := by
      intro R h z
      rw [swap_apply_def]; split_ifs with h1 h2
      · rw [h1, h]
      · rw [h2, h]
      · rfl
    by_cases hk : Quot.mk (fun x y => y = s x ∨ y = τ x) a = Quot.mk _ (σ a)
    · have k1 : orbitCount s τ ≤ orbitCount σ τ := by
        have h : ∀ x y, y = σ x ∨ y = τ x →
            Quot.mk (fun x y => y = s x ∨ y = τ x) x = Quot.mk _ y := by
          rintro x y (rfl | h)
          · rw [hσ, hsw _ hk]; exact Quot.sound (Or.inl rfl)
          · exact Quot.sound (Or.inr h)
        exact Nat.card_le_card_of_surjective (Quot.lift _ h)
          (by rintro ⟨x⟩; exact ⟨Quot.mk _ x, rfl⟩)
      have k2 : cycleCount (σ * τ) ≤ cycleCount (s * τ) + 1 := by
        rw [aux_card, aux_card]
        refine aux_qle _ _ a (σ a) fun T hS hab => ?_
        rintro x _ rfl
        have e : (s * τ) x = swap a (σ a) ((σ * τ) x) := hs' (τ x)
        rw [e, hsw _ (Quot.sound hab)]; exact Quot.sound (hS _ _ rfl)
      omega
    · have k1 : orbitCount s τ ≤ orbitCount σ τ + 1 := by
        unfold orbitCount
        refine aux_qle _ _ a (σ a) fun T hS hab => ?_
        rintro x y (rfl | h)
        · rw [hσ, hsw _ (Quot.sound hab)]; exact Quot.sound (hS _ _ (Or.inl rfl))
        · exact Quot.sound (hS _ _ (Or.inr h))
      have k2 : cycleCount (σ * τ) < cycleCount (s * τ) := by
        rw [aux_card, aux_card]
        refine aux_merge (s * τ) (σ * τ) a (σ a) (fun x => hσ (τ x)) fun e => hk ?_
        have h : ∀ x y, y = (s * τ) x →
            Quot.mk (fun x y => y = s x ∨ y = τ x) x = Quot.mk _ y := by
          rintro x _ rfl
          have h1 : Quot.mk (fun x y => y = s x ∨ y = τ x) x = Quot.mk _ (τ x) :=
            Quot.sound (Or.inr rfl)
          exact h1.trans (Quot.sound (Or.inl rfl))
        exact congrArg (Quot.lift _ h) e
      omega

lemma aux_cnt {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (n : ℕ) :
    (Finset.univ.filter fun x => (Finset.univ.filter (σ.SameCycle x)).card = n).card
      = n * σ.partition.parts.count n := by
  have hfix : ∀ x ∉ σ.support, Finset.univ.filter (σ.SameCycle x) = {x} := by
    intro x hx; ext y
    have hx' : Function.IsFixedPt σ x := notMem_support.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => (h.eq_of_left hx').symm, fun h => by subst h; exact SameCycle.refl _ _⟩
  have hsup : ∀ x ∈ σ.support, Finset.univ.filter (σ.SameCycle x) = (σ.cycleOf x).support := by
    intro x hx; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_support_cycleOf_iff, hx, and_true]
  rw [parts_partition, Multiset.count_add, Multiset.count_replicate]
  by_cases hn : n = 1
  · subst hn
    have : (Finset.univ.filter fun x => (Finset.univ.filter (σ.SameCycle x)).card = 1)
        = σ.supportᶜ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      by_cases hx : x ∈ σ.support
      · have := (mem_cycleFactorsFinset_iff.1
          (cycleOf_mem_cycleFactorsFinset_iff.2 hx)).1.two_le_card_support
        rw [hsup x hx]; exact iff_of_false (by omega) (not_not_intro hx)
      · rw [hfix x hx]; exact iff_of_true (Finset.card_singleton x) hx
    have h : 1 ∉ σ.cycleType := fun h => by have := two_le_of_mem_cycleType h; omega
    rw [this, Finset.card_compl, Multiset.count_eq_zero.2 h, if_pos rfl]; omega
  · have : (Finset.univ.filter fun x => (Finset.univ.filter (σ.SameCycle x)).card = n)
        = (σ.cycleFactorsFinset.filter fun c => c.support.card = n).biUnion support := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        by_cases hx : x ∈ σ.support
        · exact ⟨σ.cycleOf x, ⟨cycleOf_mem_cycleFactorsFinset_iff.2 hx, by rwa [hsup x hx] at h⟩,
            mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, hx⟩⟩
        · rw [hfix x hx, Finset.card_singleton] at h; exact absurd h.symm hn
      · rintro ⟨c, ⟨hc, h⟩, hx⟩
        rw [hsup x (mem_cycleFactorsFinset_support_le hc hx), ← cycle_is_cycleOf hx hc, h]
    have e : σ.cycleType.count n
        = (σ.cycleFactorsFinset.filter fun c => c.support.card = n).card := by
      rw [cycleType_def, Multiset.count_map]
      exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)
    have hs : ∑ c ∈ σ.cycleFactorsFinset.filter (fun c => c.support.card = n), c.support.card
        = (σ.cycleFactorsFinset.filter fun c => c.support.card = n).card * n :=
      Finset.sum_const_nat fun c hc => (Finset.mem_filter.1 hc).2
    rw [this, Finset.card_biUnion, hs, ← e, if_neg (by omega), add_zero, mul_comm]
    intro c hc d hd hcd
    exact (cycleFactorsFinset_pairwise_disjoint σ (Finset.mem_filter.1 hc).1
      (Finset.mem_filter.1 hd).1 hcd).disjoint_support

lemma aux_fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

lemma aux_double {p : ℕ} (π : Perm (Fin p)) :
    (rowPerm ![π, 1] * swapColumns p).partition.parts
      = π.partition.parts.map (fun l => 2 * l) := by
  obtain ⟨g, hg⟩ : ∃ g, g = rowPerm ![π, 1] * swapColumns p := ⟨_, rfl⟩
  rw [← hg]
  have g0 : ∀ c, g (0, c) = (1, c) := fun c => by rw [hg]; rfl
  have g1 : ∀ c, g (1, c) = (0, π c) := fun c => by rw [hg]; rfl
  have two : ∀ (n : ℕ) c, (g ^ (2*n)) (0, c) = (0, (π^n) c) := by
    intro n c
    induction n with
    | zero => rfl
    | succ n ih =>
      have : 2*(n+1) = 1 + 1 + 2*n := by omega
      rw [this, pow_add, pow_add, pow_one, mul_apply, mul_apply, ih, g0, g1, pow_succ' π,
        mul_apply]
  have step : ∀ z : Fin 2 × Fin p, π.SameCycle z.2 (g z).2 := by
    rintro ⟨i, c⟩
    rcases aux_fin2 i with rfl | rfl
    · rw [g0]
    · rw [g1]
      show π.SameCycle c (π c)
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  have base : ∀ x : Fin 2 × Fin p, g.SameCycle (0, x.2) x := by
    rintro ⟨i, c⟩
    rcases aux_fin2 i with rfl | rfl
    · exact SameCycle.refl _ _
    · show g.SameCycle (0, c) (1, c)
      rw [← g0]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  have same : ∀ x y, g.SameCycle x y ↔ π.SameCycle x.2 y.2 := by
    intro x y
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero => exact SameCycle.refl _ _
      | succ n ih => rw [pow_succ', mul_apply]; exact ih.trans (step _)
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      refine (base x).symm.trans (SameCycle.trans ?_ (base y))
      rw [← hn, ← two]; exact sameCycle_pow_right.2 (SameCycle.refl _ _)
  have cd : ∀ x, (Finset.univ.filter (g.SameCycle x)).card
      = 2 * (Finset.univ.filter (π.SameCycle x.2)).card := fun x => by
    have orb : Finset.univ.filter (g.SameCycle x)
        = Finset.univ ×ˢ Finset.univ.filter (π.SameCycle x.2) := by ext y; simp [same]
    rw [orb, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have key : ∀ n, n * g.partition.parts.count n = (Finset.univ.filter fun x : Fin 2 × Fin p =>
      2 * (Finset.univ.filter (π.SameCycle x.2)).card = n).card := fun n => by
    rw [← aux_cnt]; simp only [cd]
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · refine Eq.trans ?_ (Multiset.count_map_eq_count' (fun l => 2*l) _
      (fun a b h => Nat.eq_of_mul_eq_mul_left two_pos h) m).symm
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [mul_zero]
      exact (Multiset.count_eq_zero.2 fun h => (g.partition.parts_pos h).false).trans
        (Multiset.count_eq_zero.2 fun h => (π.partition.parts_pos h).false).symm
    · have h := key (2*m)
      have e : (Finset.univ.filter fun x : Fin 2 × Fin p =>
          2 * (Finset.univ.filter (π.SameCycle x.2)).card = 2*m) = Finset.univ ×ˢ
          (Finset.univ.filter fun c => (Finset.univ.filter (π.SameCycle c)).card = m) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; omega
      rw [e, Finset.card_product, Finset.card_univ, Fintype.card_fin, aux_cnt, mul_assoc] at h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.eq_of_mul_eq_mul_left two_pos h)
  · have h := key (2*m+1)
    have e : (Finset.univ.filter fun x : Fin 2 × Fin p =>
        2 * (Finset.univ.filter (π.SameCycle x.2)).card = 2*m+1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ => by omega
    rw [e, Finset.card_empty] at h
    have h0 := (Nat.mul_eq_zero.1 h).resolve_left (by omega)
    refine h0.trans (Multiset.count_eq_zero.2 fun h => ?_).symm
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.1 h
    omega

lemma aux_two (p : ℕ) (rows : Fin 2 → Perm (Fin p)) :
    (rowPerm rows * swapColumns p).partition.parts =
      (rows 0 * rows 1).partition.parts.map (fun len => 2 * len) := by
  have h : IsConj (rowPerm ![rows 0 * rows 1, 1] * swapColumns p)
      (rowPerm rows * swapColumns p) := isConj_iff.2 ⟨rowPerm ![1, rows 1], by
    rw [mul_inv_eq_iff_eq_mul]
    refine Equiv.ext fun ⟨i, c⟩ => ?_
    rcases aux_fin2 i with rfl | rfl <;> rfl⟩
  exact (congrArg Nat.Partition.parts (partition_eq_of_isConj.1 h)).symm.trans (aux_double _)

lemma aux_sign {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    sign σ = (-1) ^ (Fintype.card α + cycleCount σ) := by
  have h : σ.cycleType.sum ≤ Fintype.card α := by
    rw [sum_cycleType]; exact Finset.card_le_univ _
  have e : Fintype.card α + cycleCount σ = σ.cycleType.sum + Multiset.card σ.cycleType
      + 2 * (Fintype.card α - σ.cycleType.sum) := by
    simp only [cycleCount, parts_partition, Multiset.card_add, Multiset.card_replicate,
      ← sum_cycleType]
    omega
  rw [e, pow_add, pow_mul, sign_of_cycleType]; simp

theorem OMA.solution : type_of% @OMA.S_mo_254756.main := by
  refine ⟨fun p q rows cols => ?_, aux_two, ?_⟩
  · have h := aux_euler (columnPerm cols) (rowPerm rows)
    have hp : sign (rowPerm rows * columnPerm cols)
        = sign (rowPerm rows) * sign (columnPerm cols) := map_mul _ _ _
    rw [aux_sign, aux_sign, aux_sign, ← pow_add] at hp
    have hN : Fintype.card (Fin q × Fin p) = p * q := by simp [mul_comm]
    rw [hN] at h hp
    have par : ∀ a b : ℕ, (-1 : ℤˣ) ^ a = (-1) ^ b → a % 2 = b % 2 := by
      intro a b h
      have h' : ∀ n : ℕ, (-1 : ℤˣ) ^ n = (-1) ^ (n % 2) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [h' a, h' b] at h
      rcases Nat.mod_two_eq_zero_or_one a with x | x <;>
        rcases Nat.mod_two_eq_zero_or_one b with y | y <;>
        rw [x, y] at h <;> first | omega | exact absurd h (by decide)
    have := par _ _ hp
    exact ⟨(p * q + 2 * orbitCount (rowPerm rows) (columnPerm cols) -
      (cycleCount (rowPerm rows) + cycleCount (columnPerm cols) +
        cycleCount (rowPerm rows * columnPerm cols))) / 2, by omega⟩
  · have c3 : (finRotate 3).partition.parts = {3} := by
      rw [parts_partition, cycleType_finRotate_of_le (by norm_num),
        support_finRotate_of_le (by norm_num)]
      rfl
    have ci : (finRotate 3)⁻¹.partition.parts = {3} := by
      rw [parts_partition, cycleType_inv, support_inv, ← parts_partition, c3]
    have sq : finRotate 3 * finRotate 3 = (finRotate 3)⁻¹ := by decide
    refine ⟨fun _ => finRotate 3, ![finRotate 3, (finRotate 3)⁻¹], fun i => ⟨c3, ?_⟩, ?_, ?_⟩
    · rcases aux_fin2 i with rfl | rfl
      · exact c3
      · exact ci
    · rw [aux_two]; simp only [sq, ci]; rfl
    · have : (![finRotate 3, (finRotate 3)⁻¹] : Fin 2 → Perm (Fin 3)) 0
          * (![finRotate 3, (finRotate 3)⁻¹] : Fin 2 → Perm (Fin 3)) 1 = 1 :=
        mul_inv_cancel (finRotate 3)
      rw [aux_two, this, parts_partition, cycleType_one, support_one]
      rfl
