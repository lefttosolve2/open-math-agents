import OMAStatements.S_oeis_a400778

open OMA.S_oeis_a400778

namespace OMA.P_oeis_a400778

/-! ### Section 1: Single-cycle permutations and first-return maps -/

def IsSingleCycle {α : Type*} (f : Equiv.Perm α) : Prop :=
  Nonempty α ∧ ∀ x y : α, ∃ m : ℕ, f^[m] x = y

lemma perm_pow_apply {α : Type*} (f : Equiv.Perm α) :
    ∀ (m : ℕ) (x : α), (f ^ m) x = f^[m] x
  | 0, _ => rfl
  | m + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, perm_pow_apply f m, Function.iterate_succ_apply']

lemma perm_exists_pos_iterate_eq_self {α : Type*} [Fintype α] (f : Equiv.Perm α) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : α, f^[d] x = x := by
  have hfin : IsOfFinOrder f := isOfFinOrder_of_finite f
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨d, hd, hpow⟩
  refine ⟨d, hd, fun x => ?_⟩
  rw [← perm_pow_apply, hpow]
  rfl

lemma perm_iterate_mul {α : Type*} (f : Equiv.Perm α) (d : ℕ)
    (hd : ∀ x : α, f^[d] x = x) : ∀ (q : ℕ) (x : α), f^[q * d] x = x
  | 0, _ => by simp
  | q + 1, x => by
    rw [Nat.add_mul, one_mul, Function.iterate_add_apply, hd, perm_iterate_mul f d hd q x]

lemma perm_reach_symm {α : Type*} [Fintype α] (f : Equiv.Perm α) {x y : α}
    (h : ∃ m : ℕ, f^[m] x = y) : ∃ m' : ℕ, f^[m'] y = x := by
  rcases h with ⟨m, rfl⟩
  rcases perm_exists_pos_iterate_eq_self f with ⟨d, hd, hfd⟩
  let q := m / d + 1
  have hle : m ≤ q * d := by
    have h1 := Nat.lt_div_mul_add (a := m) hd
    dsimp [q]
    nlinarith
  refine ⟨q * d - m, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, perm_iterate_mul f d hfd q x]

lemma eqvGen_perm_iff {α : Type*} [Fintype α] (f : Equiv.Perm α) (x y : α) :
    Relation.EqvGen (fun a b => b = f a) x y ↔ ∃ m : ℕ, f^[m] x = y := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact ⟨1, hab.symm⟩
    | refl a => exact ⟨0, rfl⟩
    | symm a b _ ih => exact perm_reach_symm f ih
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with ⟨m1, rfl⟩
      rcases ih2 with ⟨m2, rfl⟩
      exact ⟨m2 + m1, Function.iterate_add_apply f m2 m1 a⟩
  · rintro ⟨m, rfl⟩
    induction m with
    | zero => exact Relation.EqvGen.refl x
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ rfl)

lemma perm_inv_iterate_eq_iff {α : Type*} (f : Equiv.Perm α) (m : ℕ) (x y : α) :
    ((f⁻¹ : Equiv.Perm α))^[m] x = y ↔ f^[m] y = x := by
  induction m generalizing x y with
  | zero => simp [eq_comm]
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih]
    exact Equiv.eq_symm_apply f

lemma isSingleCycle_inv_iff {α : Type*} (f : Equiv.Perm α) :
    IsSingleCycle f⁻¹ ↔ IsSingleCycle f := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun x y => ?_⟩
    rcases h y x with ⟨m, hm⟩
    exact ⟨m, (perm_inv_iterate_eq_iff f m y x).mp hm⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun x y => ?_⟩
    rcases h y x with ⟨m, hm⟩
    exact ⟨m, (perm_inv_iterate_eq_iff f m x y).mpr hm⟩

def AllReach {α : Type*} {n : ℕ} (f : Equiv.Perm α) (ι : Fin n ↪ α) : Prop :=
  ∀ x : α, ∃ (r : Fin n) (m : ℕ), f^[m] (ι r) = x

def FirstReturn {α : Type*} {n : ℕ} (f : Equiv.Perm α) (ι : Fin n ↪ α)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ r : Fin n, ∃ m : ℕ,
    f^[m + 1] (ι r) = ι (σ r) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ r' : Fin n, f^[j] (ι r) ≠ ι r'

lemma firstReturn_iterate {α : Type*} {n : ℕ} {f : Equiv.Perm α} {ι : Fin n ↪ α}
    {σ : Equiv.Perm (Fin n)} (hfr : FirstReturn f ι σ) :
    ∀ (t : ℕ) (r : Fin n), ∃ M : ℕ, f^[M] (ι r) = ι (σ^[t] r)
  | 0, _ => ⟨0, rfl⟩
  | t + 1, r => by
    rcases hfr r with ⟨m, hm, _⟩
    rcases firstReturn_iterate hfr t (σ r) with ⟨M, hM⟩
    refine ⟨M + (m + 1), ?_⟩
    rw [Function.iterate_add_apply, hm, hM, Function.iterate_succ_apply]

lemma isSingleCycle_iff_firstReturn {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    {f : Equiv.Perm α} {ι : Fin n ↪ α} {σ : Equiv.Perm (Fin n)}
    (hfr : FirstReturn f ι σ) :
    IsSingleCycle f ↔ AllReach f ι ∧ IsSingleCycle σ := by
  constructor
  · rintro ⟨_, hcyc⟩
    refine ⟨?_, ⟨⟨0, hn⟩⟩, ?_⟩
    · intro x
      rcases hcyc (ι ⟨0, hn⟩) x with ⟨m, hm⟩
      exact ⟨⟨0, hn⟩, m, hm⟩
    · intro r1 r2
      rcases hcyc (ι r1) (ι r2) with ⟨M, hM⟩
      suffices ∀ M (r1 r2 : Fin n), f^[M] (ι r1) = ι r2 → ∃ t : ℕ, σ^[t] r1 = r2 by
        exact this M r1 r2 hM
      intro M
      induction M using Nat.strong_induction_on with
      | h M ih =>
        intro a b hab
        cases M with
        | zero =>
          exact ⟨0, ι.injective hab⟩
        | succ M' =>
          rcases hfr a with ⟨m, hm_eq, hm_min⟩
          have hle : m + 1 ≤ M' + 1 := by
            by_contra hlt
            push Not at hlt
            exact hm_min (M' + 1) (Nat.succ_pos _) (by omega) b hab
          have hlt2 : M' + 1 - (m + 1) < M' + 1 := by omega
          have hstep : f^[M' + 1 - (m + 1)] (ι (σ a)) = ι b := by
            rw [← hm_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hab]
          rcases ih _ hlt2 (σ a) b hstep with ⟨t, ht⟩
          exact ⟨t + 1, by rw [Function.iterate_succ_apply, ht]⟩
  · rintro ⟨hreach, ⟨_, hσ⟩⟩
    refine ⟨⟨ι ⟨0, hn⟩⟩, fun x y => ?_⟩
    rcases hreach x with ⟨r1, m1, hm1⟩
    rcases hreach y with ⟨r2, m2, hm2⟩
    rcases perm_reach_symm f ⟨m1, hm1⟩ with ⟨m1', hm1'⟩
    rcases hσ r1 r2 with ⟨t, ht⟩
    rcases firstReturn_iterate hfr t r1 with ⟨M, hM⟩
    rw [ht] at hM
    refine ⟨m2 + M + m1', ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hm1', hM, hm2]

def isSingleCycleBool {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : Bool :=
  let r0 : Fin n := ⟨0, hn⟩
  ((List.range (n - 1)).all fun j => decide (σ^[j + 1] r0 ≠ r0)) &&
  decide (σ^[n] r0 = r0)

lemma iterate_mod_eq {α : Type*} (f : α → α) (x : α) (d : ℕ) (hd : 0 < d)
    (hfd : f^[d] x = x) : ∀ m : ℕ, f^[m] x = f^[m % d] x := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < d
    · rw [Nat.mod_eq_of_lt hlt]
    · push Not at hlt
      have hsub : m - d < m := by omega
      have hmod : (m - d) % d = m % d := by
        have := Nat.mod_eq_sub_mod hlt
        omega
      rw [← hmod, ← ih (m - d) hsub]
      calc f^[m] x = f^[m - d + d] x := by rw [Nat.sub_add_cancel hlt]
        _ = f^[m - d] (f^[d] x) := Function.iterate_add_apply f (m - d) d x
        _ = f^[m - d] x := by rw [hfd]

lemma isSingleCycleBool_eq_true_iff {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    isSingleCycleBool hn σ = true ↔ IsSingleCycle σ := by
  let r0 : Fin n := ⟨0, hn⟩
  have hdef : isSingleCycleBool hn σ = true ↔
      (∀ j < n - 1, σ^[j + 1] r0 ≠ r0) ∧ σ^[n] r0 = r0 := by
    simp only [isSingleCycleBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, r0]
  rw [hdef]
  constructor
  · rintro ⟨hne, hper⟩
    have hinj : Function.Injective (fun i : Fin n => σ^[i.val] r0) := by
      intro a b hab
      dsimp only at hab
      by_contra hne_ab
      have hdiff : ∀ x y : Fin n, σ^[x.val] r0 = σ^[y.val] r0 → x.val < y.val → False := by
        intro x y hxy hlt
        have h1 : σ^[x.val] (σ^[y.val - x.val] r0) = σ^[x.val] r0 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt), hxy.symm]
        have h2 : σ^[y.val - x.val] r0 = r0 := (σ.injective.iterate x.val) h1
        have h3 := hne (y.val - x.val - 1) (by omega)
        have h4 : y.val - x.val - 1 + 1 = y.val - x.val := by omega
        rw [h4] at h3
        exact h3 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · exact hdiff a b hab hlt
      · exact hdiff b a hab.symm hgt
    have hsurj : Function.Surjective (fun i : Fin n => σ^[i.val] r0) :=
      Finite.injective_iff_surjective.mp hinj
    refine ⟨⟨r0⟩, fun x y => ?_⟩
    rcases hsurj x with ⟨a, ha⟩
    rcases hsurj y with ⟨b, hb⟩
    dsimp only at ha hb
    refine ⟨b.val + (n - a.val), ?_⟩
    rw [← ha, ← hb, ← Function.iterate_add_apply, add_assoc,
      Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Function.iterate_add_apply, hper]
  · rintro ⟨_, hcyc⟩
    have hex : ∃ m : ℕ, 1 ≤ m ∧ σ^[m] r0 = r0 := by
      rcases perm_exists_pos_iterate_eq_self σ with ⟨d, hd, hfd⟩
      exact ⟨d, hd, hfd r0⟩
    classical
    let d := Nat.find hex
    have hd_spec : 1 ≤ d ∧ σ^[d] r0 = r0 := Nat.find_spec hex
    have hd_min : ∀ m < d, ¬(1 ≤ m ∧ σ^[m] r0 = r0) := fun m hm => Nat.find_min hex hm
    have hsurj_d : Function.Surjective (fun i : Fin d => σ^[i.val] r0) := by
      intro y
      rcases hcyc r0 y with ⟨m, hm⟩
      refine ⟨⟨m % d, Nat.mod_lt m hd_spec.1⟩, ?_⟩
      dsimp only
      rw [← iterate_mod_eq σ r0 d hd_spec.1 hd_spec.2 m, hm]
    have hn_le_d : n ≤ d := by
      have := Fintype.card_le_of_surjective _ hsurj_d
      simpa using this
    have hd_le_n : d ≤ n := by
      by_contra hgt
      push Not at hgt
      have hnot_inj : ¬ Function.Injective (fun i : Fin (n + 1) => σ^[i.val] r0) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨a, b, hab, hne_ab⟩
      have hdiff : ∀ x y : Fin (n + 1), σ^[x.val] r0 = σ^[y.val] r0 → x.val < y.val → False := by
        intro x y hxy hlt
        have h1 : σ^[x.val] (σ^[y.val - x.val] r0) = σ^[x.val] r0 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt), hxy.symm]
        have h2 : σ^[y.val - x.val] r0 = r0 := (σ.injective.iterate x.val) h1
        exact hd_min (y.val - x.val) (by omega) ⟨by omega, h2⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · exact hdiff a b hab hlt
      · exact hdiff b a hab.symm hgt
    have hdn : d = n := le_antisymm hd_le_n hn_le_d
    refine ⟨fun j hj => ?_, ?_⟩
    · intro heq
      exact hd_min (j + 1) (by omega) ⟨by omega, heq⟩
    · have hspec := hd_spec.2
      rwa [hdn] at hspec

/-! ### Section 2: Placements as vertical and horizontal bitmasks -/

abbrev VMask (n : ℕ) := Fin n → Bool
abbrev HMask (n : ℕ) := Fin (n - 1) → Bool
abbrev Config (n k : ℕ) := (Fin k → VMask n) × (Fin (k + 1) → HMask n)

lemma mem_internalSides_vert {n k r c : ℕ} :
    (2 * c + 2, 2 * r + 1) ∈ internalSides n (k + 1) ↔ r < n ∧ c < k := by
  simp only [internalSides, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨r', c'⟩, ⟨hr', hc'⟩, h1, h2⟩ | ⟨⟨r', c'⟩, _, h1, _⟩)
    · exact ⟨by omega, by omega⟩
    · omega
  · rintro ⟨hr, hc⟩
    exact Or.inl ⟨(r, c), ⟨hr, hc⟩, rfl, rfl⟩

lemma mem_internalSides_horiz {n k r c : ℕ} :
    (2 * c + 1, 2 * r + 2) ∈ internalSides n (k + 1) ↔ r < n - 1 ∧ c < k + 1 := by
  simp only [internalSides, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨r', c'⟩, _, h1, _⟩ | ⟨⟨r', c'⟩, ⟨hr', hc'⟩, h1, h2⟩)
    · omega
    · exact ⟨by omega, by omega⟩
  · rintro ⟨hr, hc⟩
    exact Or.inr ⟨(r, c), ⟨hr, hc⟩, rfl, rfl⟩

lemma not_mem_internalSides_north {n k c : ℕ} :
    (2 * c + 1, 0) ∉ internalSides n (k + 1) := by
  simp only [internalSides, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
  rintro (⟨⟨r', c'⟩, _, _, h2⟩ | ⟨⟨r', c'⟩, _, _, h2⟩) <;> omega

lemma not_mem_internalSides_west {n k r : ℕ} :
    (0, 2 * r + 1) ∉ internalSides n (k + 1) := by
  simp only [internalSides, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
  rintro (⟨⟨r', c'⟩, _, h1, _⟩ | ⟨⟨r', c'⟩, _, h1, _⟩) <;> omega

def toFinset {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n) : Finset Point :=
  (internalSides n (k + 1)).filter fun pt =>
    if pt.1 % 2 = 0 then
      if hc : pt.1 / 2 - 1 < k then
        if hr : pt.2 / 2 < n then v ⟨pt.1 / 2 - 1, hc⟩ ⟨pt.2 / 2, hr⟩ else false
      else false
    else
      if hc : pt.1 / 2 < k + 1 then
        if hr : pt.2 / 2 - 1 < n - 1 then h ⟨pt.1 / 2, hc⟩ ⟨pt.2 / 2 - 1, hr⟩ else false
      else false

def toPlacement {n k : ℕ} (cfg : Config n k) : Placement n (k + 1) :=
  ⟨toFinset cfg.1 cfg.2, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

def ofPlacement {n k : ℕ} (p : Placement n (k + 1)) : Config n k :=
  (fun c r => decide ((2 * c.val + 2, 2 * r.val + 1) ∈ p.val),
   fun c r => decide ((2 * c.val + 1, 2 * r.val + 2) ∈ p.val))

lemma mem_toPlacement_vert {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    {r c : ℕ} (hr : r < n) (hc : c < k) :
    (2 * c + 2, 2 * r + 1) ∈ (toPlacement (v, h)).val ↔ v ⟨c, hc⟩ ⟨r, hr⟩ = true := by
  have hm : (2 * c + 2, 2 * r + 1) ∈ internalSides n (k + 1) :=
    mem_internalSides_vert.mpr ⟨hr, hc⟩
  have h1 : (2 * c + 2) % 2 = 0 := by omega
  have h2 : (2 * c + 2) / 2 - 1 = c := by omega
  have h3 : (2 * r + 1) / 2 = r := by omega
  simp only [toPlacement, toFinset, Finset.mem_filter, hm, true_and, h1, ↓reduceIte, h2, h3, hc,
    hr, ↓reduceDIte]

lemma mem_toPlacement_horiz {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    {r c : ℕ} (hr : r < n - 1) (hc : c < k + 1) :
    (2 * c + 1, 2 * r + 2) ∈ (toPlacement (v, h)).val ↔ h ⟨c, hc⟩ ⟨r, hr⟩ = true := by
  have hm : (2 * c + 1, 2 * r + 2) ∈ internalSides n (k + 1) :=
    mem_internalSides_horiz.mpr ⟨hr, hc⟩
  have h1 : (2 * c + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * c + 1) / 2 = c := by omega
  have h3 : (2 * r + 2) / 2 - 1 = r := by omega
  simp only [toPlacement, toFinset, Finset.mem_filter, hm, true_and, h1, ↓reduceIte, h2, h3, hc,
    hr, ↓reduceDIte]

def placementEquiv (n k : ℕ) : Placement n (k + 1) ≃ Config n k where
  toFun := ofPlacement
  invFun := toPlacement
  left_inv p := by
    apply Subtype.ext
    ext pt
    constructor
    · intro hmem
      have hsub := Finset.mem_powerset.mp p.2
      simp only [toPlacement, toFinset, Finset.mem_filter] at hmem
      rcases hmem with ⟨hint, hpred⟩
      simp only [internalSides, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hint
      rcases hint with ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩ | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩
      · have h1 : (2 * c + 2) % 2 = 0 := by omega
        have h2 : (2 * c + 2) / 2 - 1 = c := by omega
        have h3 : (2 * r + 1) / 2 = r := by omega
        simp only [ofPlacement, h1, ↓reduceIte, h2, h3, hc, hr, ↓reduceDIte,
          decide_eq_true_eq] at hpred
        exact hpred
      · have h1 : (2 * c + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * c + 1) / 2 = c := by omega
        have h3 : (2 * r + 2) / 2 - 1 = r := by omega
        simp only [ofPlacement, h1, ↓reduceIte, h2, h3, hc, hr, ↓reduceDIte,
          decide_eq_true_eq] at hpred
        exact hpred
    · intro hmem
      have hint : pt ∈ internalSides n (k + 1) := Finset.mem_powerset.mp p.2 hmem
      simp only [toPlacement, toFinset, Finset.mem_filter]
      refine ⟨hint, ?_⟩
      simp only [internalSides, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hint
      rcases hint with ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩ | ⟨⟨r, c⟩, ⟨hr, hc⟩, rfl⟩
      · have h1 : (2 * c + 2) % 2 = 0 := by omega
        have h2 : (2 * c + 2) / 2 - 1 = c := by omega
        have h3 : (2 * r + 1) / 2 = r := by omega
        simp only [ofPlacement, h1, ↓reduceIte, h2, h3, hc, hr, ↓reduceDIte,
          decide_eq_true_eq]
        exact hmem
      · have h1 : (2 * c + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * c + 1) / 2 = c := by omega
        have h3 : (2 * r + 2) / 2 - 1 = r := by omega
        simp only [ofPlacement, h1, ↓reduceIte, h2, h3, hc, hr, ↓reduceDIte,
          decide_eq_true_eq]
        exact hmem
  right_inv cfg := by
    rcases cfg with ⟨v, h⟩
    ext c r
    · simp only [ofPlacement]
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_toPlacement_vert v h r.isLt c.isLt))
    · simp only [ofPlacement]
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_toPlacement_horiz v h r.isLt c.isLt))

/-! ### Section 3: Exact side-mate involution and strand contraction -/

abbrev Port (n : ℕ) := Fin n × Bool
abbrev Strand (n k : ℕ) := Fin (k + 1) × Port n

def colPermFun {n : ℕ} (hm : HMask n) : Port n → Port n
  | (r, false) =>
    if hr : r.val + 1 < n then
      if hm ⟨r.val, by omega⟩ then (r, true) else (⟨r.val + 1, hr⟩, false)
    else (r, true)
  | (r, true) =>
    if hr : 0 < r.val then
      if hm ⟨r.val - 1, by omega⟩ then (r, false) else (⟨r.val - 1, by omega⟩, true)
    else (r, false)

def colPermInvFun {n : ℕ} (hm : HMask n) : Port n → Port n
  | (r, false) =>
    if hr : 0 < r.val then
      if hm ⟨r.val - 1, by omega⟩ then (r, true) else (⟨r.val - 1, by omega⟩, false)
    else (r, true)
  | (r, true) =>
    if hr : r.val + 1 < n then
      if hm ⟨r.val, by omega⟩ then (r, false) else (⟨r.val + 1, hr⟩, true)
    else (r, false)

def colPerm {n : ℕ} (hm : HMask n) : Equiv.Perm (Port n) where
  toFun := colPermFun hm
  invFun := colPermInvFun hm
  left_inv x := by
    rcases x with ⟨r, b⟩
    cases b
    · simp only [colPermFun]
      by_cases hr : r.val + 1 < n
      · simp only [hr, ↓reduceDIte]
        cases hval : hm ⟨r.val, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, colPermInvFun]
          have hpos : 0 < r.val + 1 := Nat.succ_pos _
          simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, hval, Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, colPermInvFun, hr, ↓reduceDIte, hval, ↓reduceIte]
      · simp only [hr, ↓reduceDIte, colPermInvFun]
    · simp only [colPermFun]
      by_cases hr : 0 < r.val
      · simp only [hr, ↓reduceDIte]
        cases hval : hm ⟨r.val - 1, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, colPermInvFun]
          have hlt : r.val - 1 + 1 < n := by omega
          simp only [hlt, ↓reduceDIte, hval, Bool.false_eq_true, ↓reduceIte]
          ext
          · simp; omega
          · rfl
        · simp only [↓reduceIte, colPermInvFun, hr, ↓reduceDIte, hval, ↓reduceIte]
      · simp only [hr, ↓reduceDIte, colPermInvFun]
  right_inv x := by
    rcases x with ⟨r, b⟩
    cases b
    · simp only [colPermInvFun]
      by_cases hr : 0 < r.val
      · simp only [hr, ↓reduceDIte]
        cases hval : hm ⟨r.val - 1, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, colPermFun]
          have hlt : r.val - 1 + 1 < n := by omega
          simp only [hlt, ↓reduceDIte, hval, Bool.false_eq_true, ↓reduceIte]
          ext
          · simp; omega
          · rfl
        · simp only [↓reduceIte, colPermFun, hr, ↓reduceDIte, hval, ↓reduceIte]
      · simp only [hr, ↓reduceDIte, colPermFun]
    · simp only [colPermInvFun]
      by_cases hr : r.val + 1 < n
      · simp only [hr, ↓reduceDIte]
        cases hval : hm ⟨r.val, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, colPermFun]
          have hpos : 0 < r.val + 1 := Nat.succ_pos _
          simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, hval, Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, colPermFun, hr, ↓reduceDIte, hval, ↓reduceIte]
      · simp only [hr, ↓reduceDIte, colPermFun]

def portParity {n : ℕ} (e : Port n) : Bool :=
  (e.1.val % 2 == 1) ^^ e.2

def goesEast {n k : ℕ} (c : Fin (k + 1)) (e : Port n) : Bool :=
  (c.val % 2 == 0) == (!portParity e)

lemma portParity_flip {n : ℕ} (r : Fin n) (b : Bool) :
    portParity (r, !b) = !portParity (r, b) := by
  simp only [portParity]
  cases b <;> cases (r.val % 2 == 1) <;> rfl

lemma portParity_colPerm {n : ℕ} (hm : HMask n) (e : Port n) :
    portParity (colPerm hm e) = !portParity e := by
  rcases e with ⟨r, b⟩
  cases b
  · simp only [colPerm, Equiv.coe_fn_mk, colPermFun]
    split_ifs with hr hval
    · exact portParity_flip r false
    · simp only [portParity]
      have : ((r.val + 1) % 2 == 1) = !(r.val % 2 == 1) := by
        cases hmod : r.val % 2 with
        | zero =>
          have : (r.val + 1) % 2 = 1 := by omega
          simp [this]
        | succ m =>
          have h1 : m = 0 := by omega
          subst h1
          have : (r.val + 1) % 2 = 0 := by omega
          simp [this]
      rw [this]; cases (r.val % 2 == 1) <;> rfl
    · exact portParity_flip r false
  · simp only [colPerm, Equiv.coe_fn_mk, colPermFun]
    split_ifs with hr hval
    · exact portParity_flip r true
    · simp only [portParity]
      have : ((r.val - 1) % 2 == 1) = !(r.val % 2 == 1) := by
        cases hmod : r.val % 2 with
        | zero =>
          have : (r.val - 1) % 2 = 1 := by omega
          simp [this]
        | succ m =>
          have h1 : m = 0 := by omega
          subst h1
          have : (r.val - 1) % 2 = 0 := by omega
          simp [this]
      rw [this]; cases (r.val % 2 == 1) <;> rfl
    · exact portParity_flip r true

lemma portParity_colPerm_symm {n : ℕ} (hm : HMask n) (e : Port n) :
    portParity ((colPerm hm).symm e) = !portParity e := by
  have h := portParity_colPerm hm ((colPerm hm).symm e)
  rw [Equiv.apply_symm_apply] at h
  cases h1 : portParity e <;> cases h2 : portParity ((colPerm hm).symm e) <;> simp_all

def eastMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n) :
    Strand n k → Strand n k
  | (c, e) =>
    if hc : c.val < k then
      if v ⟨c.val, hc⟩ e.1 then
        (c, (e.1, !e.2))
      else
        (⟨c.val + 1, by omega⟩, colPerm (h ⟨c.val + 1, by omega⟩) e)
    else
      (c, (e.1, !e.2))

def westMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n) :
    Strand n k → Strand n k
  | (c, e) =>
    let w := (colPerm (h c)).symm e
    if hc : 0 < c.val then
      if v ⟨c.val - 1, by omega⟩ w.1 then
        (c, colPerm (h c) (w.1, !w.2))
      else
        (⟨c.val - 1, by omega⟩, w)
    else
      (c, colPerm (h c) (w.1, !w.2))

lemma goesEast_flip {n k : ℕ} (c : Fin (k + 1)) (r : Fin n) (b : Bool) :
    goesEast c (r, !b) = !goesEast c (r, b) := by
  simp only [goesEast, portParity_flip]
  cases (c.val % 2 == 0) <;> cases portParity (r, b) <;> rfl

lemma goesEast_succ_colPerm {n k : ℕ} (c : Fin (k + 1)) (hc : c.val + 1 < k + 1)
    (hm : HMask n) (e : Port n) :
    goesEast ⟨c.val + 1, hc⟩ (colPerm hm e) = goesEast c e := by
  simp only [goesEast, portParity_colPerm]
  have hmod : ((c.val + 1) % 2 == 0) = !(c.val % 2 == 0) := by
    cases h0 : c.val % 2 with
    | zero =>
      have : (c.val + 1) % 2 = 1 := by omega
      simp [this]
    | succ m =>
      have : (c.val + 1) % 2 = 0 := by omega
      simp [this]
  rw [hmod]
  cases (c.val % 2 == 0) <;> cases portParity e <;> rfl

lemma goesEast_pred_colPerm_symm {n k : ℕ} (c : Fin (k + 1)) (hc : 0 < c.val)
    (hm : HMask n) (e : Port n) :
    goesEast (⟨c.val - 1, by omega⟩ : Fin (k + 1)) ((colPerm hm).symm e) = goesEast c e := by
  simp only [goesEast, portParity_colPerm_symm]
  have hmod : ((c.val - 1) % 2 == 0) = !(c.val % 2 == 0) := by
    cases h0 : c.val % 2 with
    | zero =>
      have : (c.val - 1) % 2 = 1 := by omega
      simp [this]
    | succ m =>
      have : (c.val - 1) % 2 = 0 := by omega
      simp [this]
  rw [hmod]
  cases (c.val % 2 == 0) <;> cases portParity e <;> rfl

lemma goesEast_westReflect {n k : ℕ} (c : Fin (k + 1)) (hm : HMask n) (e : Port n) :
    goesEast c (colPerm hm (((colPerm hm).symm e).1, !((colPerm hm).symm e).2)) =
      !goesEast c e := by
  simp only [goesEast, portParity_colPerm, portParity_flip, Prod.mk.eta, portParity_colPerm_symm]
  cases (c.val % 2 == 0) <;> cases portParity e <;> rfl

def nextStrandFun {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (x : Strand n k) : Strand n k :=
  if goesEast x.1 x.2 then eastMate v h x else westMate v h x

def prevStrandFun {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (x : Strand n k) : Strand n k :=
  if goesEast x.1 x.2 then westMate v h x else eastMate v h x

lemma prevStrandFun_eastMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (c : Fin (k + 1)) (e : Port n) (hge : goesEast c e = true) :
    prevStrandFun v h (eastMate v h (c, e)) = (c, e) := by
  simp only [eastMate]
  by_cases hc : c.val < k
  · simp only [hc, ↓reduceDIte]
    cases hv : v ⟨c.val, hc⟩ e.1
    · simp only [Bool.false_eq_true, ↓reduceIte, prevStrandFun]
      rw [goesEast_succ_colPerm c (by omega) (h ⟨c.val + 1, by omega⟩) e, hge]
      simp only [↓reduceIte, westMate, Equiv.symm_apply_apply]
      have hpos : 0 < c.val + 1 := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, hv, Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, prevStrandFun]
      rw [goesEast_flip c e.1 e.2, hge]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eastMate, hc, ↓reduceDIte, hv,
        ↓reduceIte, Bool.not_not]
  · simp only [hc, ↓reduceDIte, prevStrandFun]
    rw [goesEast_flip c e.1 e.2, hge]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eastMate, hc, ↓reduceDIte,
      Bool.not_not]

lemma prevStrandFun_westMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (c : Fin (k + 1)) (e : Port n) (hge : goesEast c e = false) :
    prevStrandFun v h (westMate v h (c, e)) = (c, e) := by
  simp only [westMate]
  set w := (colPerm (h c)).symm e with hw_def
  by_cases hc : 0 < c.val
  · simp only [hc, ↓reduceDIte]
    cases hv : v ⟨c.val - 1, by omega⟩ w.1
    · simp only [Bool.false_eq_true, ↓reduceIte, prevStrandFun]
      rw [goesEast_pred_colPerm_symm c hc (h c) e, hge]
      simp only [Bool.false_eq_true, ↓reduceIte, eastMate]
      have hlt : c.val - 1 < k := by omega
      simp only [hlt, ↓reduceDIte, hv, Bool.false_eq_true, ↓reduceIte]
      have hc_eq : (⟨c.val - 1 + 1, by omega⟩ : Fin (k + 1)) = c := by ext; simp; omega
      simp only [hc_eq, hw_def, Equiv.apply_symm_apply]
    · simp only [↓reduceIte, prevStrandFun]
      rw [hw_def, goesEast_westReflect c (h c) e, hge]
      simp only [Bool.not_false, ↓reduceIte, westMate, Equiv.symm_apply_apply, hc, ↓reduceDIte]
      rw [← hw_def, hv]
      simp only [↓reduceIte, Bool.not_not, Prod.mk.eta, hw_def, Equiv.apply_symm_apply]
  · simp only [hc, ↓reduceDIte, prevStrandFun]
    rw [hw_def, goesEast_westReflect c (h c) e, hge]
    simp only [Bool.not_false, ↓reduceIte, westMate, Equiv.symm_apply_apply, hc, ↓reduceDIte,
      Bool.not_not, Prod.mk.eta, Equiv.apply_symm_apply]

lemma nextStrandFun_westMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (c : Fin (k + 1)) (e : Port n) (hge : goesEast c e = true) :
    nextStrandFun v h (westMate v h (c, e)) = (c, e) := by
  simp only [westMate]
  set w := (colPerm (h c)).symm e with hw_def
  by_cases hc : 0 < c.val
  · simp only [hc, ↓reduceDIte]
    cases hv : v ⟨c.val - 1, by omega⟩ w.1
    · simp only [Bool.false_eq_true, ↓reduceIte, nextStrandFun]
      rw [goesEast_pred_colPerm_symm c hc (h c) e, hge]
      simp only [↓reduceIte, eastMate]
      have hlt : c.val - 1 < k := by omega
      simp only [hlt, ↓reduceDIte, hv, Bool.false_eq_true, ↓reduceIte]
      have hc_eq : (⟨c.val - 1 + 1, by omega⟩ : Fin (k + 1)) = c := by ext; simp; omega
      simp only [hc_eq, hw_def, Equiv.apply_symm_apply]
    · simp only [↓reduceIte, nextStrandFun]
      rw [hw_def, goesEast_westReflect c (h c) e, hge]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, westMate, Equiv.symm_apply_apply,
        hc, ↓reduceDIte]
      rw [← hw_def, hv]
      simp only [↓reduceIte, Bool.not_not, Prod.mk.eta, hw_def, Equiv.apply_symm_apply]
  · simp only [hc, ↓reduceDIte, nextStrandFun]
    rw [hw_def, goesEast_westReflect c (h c) e, hge]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, westMate, Equiv.symm_apply_apply,
      hc, ↓reduceDIte, Bool.not_not, Prod.mk.eta, Equiv.apply_symm_apply]

lemma nextStrandFun_eastMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (c : Fin (k + 1)) (e : Port n) (hge : goesEast c e = false) :
    nextStrandFun v h (eastMate v h (c, e)) = (c, e) := by
  simp only [eastMate]
  by_cases hc : c.val < k
  · simp only [hc, ↓reduceDIte]
    cases hv : v ⟨c.val, hc⟩ e.1
    · simp only [Bool.false_eq_true, ↓reduceIte, nextStrandFun]
      rw [goesEast_succ_colPerm c (by omega) (h ⟨c.val + 1, by omega⟩) e, hge]
      simp only [Bool.false_eq_true, ↓reduceIte, westMate, Equiv.symm_apply_apply]
      have hpos : 0 < c.val + 1 := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, hv, Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, nextStrandFun]
      rw [goesEast_flip c e.1 e.2, hge]
      simp only [Bool.not_false, ↓reduceIte, eastMate, hc, ↓reduceDIte, hv, ↓reduceIte,
        Bool.not_not]
  · simp only [hc, ↓reduceDIte, nextStrandFun]
    rw [goesEast_flip c e.1 e.2, hge]
    simp only [Bool.not_false, ↓reduceIte, eastMate, hc, ↓reduceDIte, Bool.not_not]

def nextStrand {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n) :
    Equiv.Perm (Strand n k) where
  toFun := nextStrandFun v h
  invFun := prevStrandFun v h
  left_inv x := by
    rcases x with ⟨c, e⟩
    simp only [nextStrandFun]
    cases hge : goesEast c e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact prevStrandFun_westMate v h c e hge
    · simp only [↓reduceIte]
      exact prevStrandFun_eastMate v h c e hge
  right_inv x := by
    rcases x with ⟨c, e⟩
    simp only [prevStrandFun]
    cases hge : goesEast c e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nextStrandFun_eastMate v h c e hge
    · simp only [↓reduceIte]
      exact nextStrandFun_westMate v h c e hge

def sideMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n) :
    Flag n (k + 1) → Flag n (k + 1)
  | (((r, c), arc), b) =>
    match arc, b with
    | ⟨0, _⟩, false =>
      if hr : 0 < r.val then
        if h c ⟨r.val - 1, by omega⟩ then (((r, c), 3), true)
        else (((⟨r.val - 1, by omega⟩, c), 2), false)
      else (((r, c), 3), true)
    | ⟨3, _⟩, true =>
      if hr : 0 < r.val then
        if h c ⟨r.val - 1, by omega⟩ then (((r, c), 0), false)
        else (((⟨r.val - 1, by omega⟩, c), 1), true)
      else (((r, c), 0), false)
    | ⟨1, _⟩, true =>
      if hr : r.val + 1 < n then
        if h c ⟨r.val, by omega⟩ then (((r, c), 2), false)
        else (((⟨r.val + 1, hr⟩, c), 3), true)
      else (((r, c), 2), false)
    | ⟨2, _⟩, false =>
      if hr : r.val + 1 < n then
        if h c ⟨r.val, by omega⟩ then (((r, c), 1), true)
        else (((⟨r.val + 1, hr⟩, c), 0), false)
      else (((r, c), 1), true)
    | ⟨0, _⟩, true =>
      if hc : c.val < k then
        if v ⟨c.val, hc⟩ r then (((r, c), 1), false)
        else (((r, ⟨c.val + 1, by omega⟩), 2), true)
      else (((r, c), 1), false)
    | ⟨1, _⟩, false =>
      if hc : c.val < k then
        if v ⟨c.val, hc⟩ r then (((r, c), 0), true)
        else (((r, ⟨c.val + 1, by omega⟩), 3), false)
      else (((r, c), 0), true)
    | ⟨2, _⟩, true =>
      if hc : 0 < c.val then
        if v ⟨c.val - 1, by omega⟩ r then (((r, c), 3), false)
        else (((r, ⟨c.val - 1, by omega⟩), 0), true)
      else (((r, c), 3), false)
    | ⟨3, _⟩, false =>
      if hc : 0 < c.val then
        if v ⟨c.val - 1, by omega⟩ r then (((r, c), 2), true)
        else (((r, ⟨c.val - 1, by omega⟩), 1), false)
      else (((r, c), 2), true)

lemma atSide_iff_eq_sideMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (f g : Flag n (k + 1)) :
    atSide (toPlacement (v, h)) f g ↔ g = sideMate v h f := by
  rcases f with ⟨⟨⟨r, c⟩, arc⟩, b⟩
  rcases g with ⟨⟨⟨r', c'⟩, arc'⟩, b'⟩
  fin_cases arc <;> cases b
  · -- (0, false), side = 0, midpoint = (2c+1, 2r)
    by_cases hr : 0 < r.val
    · have hint : (2 * c.val + 1, 2 * r.val) ∈ internalSides n (k + 1) := by
        have : (2 * c.val + 1, 2 * (r.val - 1) + 2) ∈ internalSides n (k + 1) :=
          mem_internalSides_horiz.mpr ⟨by omega, c.isLt⟩
        rwa [show 2 * (r.val - 1) + 2 = 2 * r.val by omega] at this
      have hmem : (2 * c.val + 1, 2 * r.val) ∈ (toPlacement (v, h)).val ↔
          h c ⟨r.val - 1, by omega⟩ = true := by
        have := mem_toPlacement_horiz v h (r := r.val - 1) (c := c.val) (by omega) c.isLt
        rwa [show 2 * (r.val - 1) + 2 = 2 * r.val by omega] at this
      by_cases hv : h c ⟨r.val - 1, by omega⟩ = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hr0 : r.val = 0 := by omega
      have hnot : (2 * c.val + 1, 2 * r.val) ∉ internalSides n (k + 1) := by
        rw [hr0]; exact not_mem_internalSides_north
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)
  · -- (0, true), side = 1, midpoint = (2c+2, 2r+1)
    by_cases hc : c.val < k
    · have hint : (2 * c.val + 2, 2 * r.val + 1) ∈ internalSides n (k + 1) :=
        mem_internalSides_vert.mpr ⟨r.isLt, hc⟩
      have hmem : (2 * c.val + 2, 2 * r.val + 1) ∈ (toPlacement (v, h)).val ↔
          v ⟨c.val, hc⟩ r = true := mem_toPlacement_vert v h r.isLt hc
      by_cases hv : v ⟨c.val, hc⟩ r = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hnot : (2 * c.val + 2, 2 * r.val + 1) ∉ internalSides n (k + 1) := by
        rw [mem_internalSides_vert]; omega
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)
  · -- (1, false), side = 1, midpoint = (2c+2, 2r+1)
    by_cases hc : c.val < k
    · have hint : (2 * c.val + 2, 2 * r.val + 1) ∈ internalSides n (k + 1) :=
        mem_internalSides_vert.mpr ⟨r.isLt, hc⟩
      have hmem : (2 * c.val + 2, 2 * r.val + 1) ∈ (toPlacement (v, h)).val ↔
          v ⟨c.val, hc⟩ r = true := mem_toPlacement_vert v h r.isLt hc
      by_cases hv : v ⟨c.val, hc⟩ r = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hnot : (2 * c.val + 2, 2 * r.val + 1) ∉ internalSides n (k + 1) := by
        rw [mem_internalSides_vert]; omega
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)
  · -- (1, true), side = 2, midpoint = (2c+1, 2r+2)
    by_cases hr : r.val + 1 < n
    · have hint : (2 * c.val + 1, 2 * r.val + 2) ∈ internalSides n (k + 1) :=
        mem_internalSides_horiz.mpr ⟨by omega, c.isLt⟩
      have hmem : (2 * c.val + 1, 2 * r.val + 2) ∈ (toPlacement (v, h)).val ↔
          h c ⟨r.val, by omega⟩ = true := mem_toPlacement_horiz v h (by omega) c.isLt
      by_cases hv : h c ⟨r.val, by omega⟩ = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hnot : (2 * c.val + 1, 2 * r.val + 2) ∉ internalSides n (k + 1) := by
        rw [mem_internalSides_horiz]; omega
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)
  · -- (2, false), side = 2, midpoint = (2c+1, 2r+2)
    by_cases hr : r.val + 1 < n
    · have hint : (2 * c.val + 1, 2 * r.val + 2) ∈ internalSides n (k + 1) :=
        mem_internalSides_horiz.mpr ⟨by omega, c.isLt⟩
      have hmem : (2 * c.val + 1, 2 * r.val + 2) ∈ (toPlacement (v, h)).val ↔
          h c ⟨r.val, by omega⟩ = true := mem_toPlacement_horiz v h (by omega) c.isLt
      by_cases hv : h c ⟨r.val, by omega⟩ = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hnot : (2 * c.val + 1, 2 * r.val + 2) ∉ internalSides n (k + 1) := by
        rw [mem_internalSides_horiz]; omega
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)
  · -- (2, true), side = 3, midpoint = (2c, 2r+1)
    by_cases hc : 0 < c.val
    · have hint : (2 * c.val, 2 * r.val + 1) ∈ internalSides n (k + 1) := by
        have := mem_internalSides_vert (n := n) (k := k) (r := r.val) (c := c.val - 1)
          |>.mpr ⟨r.isLt, by omega⟩
        rwa [show 2 * (c.val - 1) + 2 = 2 * c.val by omega] at this
      have hmem : (2 * c.val, 2 * r.val + 1) ∈ (toPlacement (v, h)).val ↔
          v ⟨c.val - 1, by omega⟩ r = true := by
        have := mem_toPlacement_vert v h (r := r.val) (c := c.val - 1) r.isLt (by omega)
        rwa [show 2 * (c.val - 1) + 2 = 2 * c.val by omega] at this
      by_cases hv : v ⟨c.val - 1, by omega⟩ r = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hc0 : c.val = 0 := by omega
      have hnot : (2 * c.val, 2 * r.val + 1) ∉ internalSides n (k + 1) := by
        rw [hc0]; exact not_mem_internalSides_west
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)
  · -- (3, false), side = 3, midpoint = (2c, 2r+1)
    by_cases hc : 0 < c.val
    · have hint : (2 * c.val, 2 * r.val + 1) ∈ internalSides n (k + 1) := by
        have := mem_internalSides_vert (n := n) (k := k) (r := r.val) (c := c.val - 1)
          |>.mpr ⟨r.isLt, by omega⟩
        rwa [show 2 * (c.val - 1) + 2 = 2 * c.val by omega] at this
      have hmem : (2 * c.val, 2 * r.val + 1) ∈ (toPlacement (v, h)).val ↔
          v ⟨c.val - 1, by omega⟩ r = true := by
        have := mem_toPlacement_vert v h (r := r.val) (c := c.val - 1) r.isLt (by omega)
        rwa [show 2 * (c.val - 1) + 2 = 2 * c.val by omega] at this
      by_cases hv : v ⟨c.val - 1, by omega⟩ r = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hc0 : c.val = 0 := by omega
      have hnot : (2 * c.val, 2 * r.val + 1) ∉ internalSides n (k + 1) := by
        rw [hc0]; exact not_mem_internalSides_west
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hc, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)
  · -- (3, true), side = 0, midpoint = (2c+1, 2r)
    by_cases hr : 0 < r.val
    · have hint : (2 * c.val + 1, 2 * r.val) ∈ internalSides n (k + 1) := by
        have : (2 * c.val + 1, 2 * (r.val - 1) + 2) ∈ internalSides n (k + 1) :=
          mem_internalSides_horiz.mpr ⟨by omega, c.isLt⟩
        rwa [show 2 * (r.val - 1) + 2 = 2 * r.val by omega] at this
      have hmem : (2 * c.val + 1, 2 * r.val) ∈ (toPlacement (v, h)).val ↔
          h c ⟨r.val - 1, by omega⟩ = true := by
        have := mem_toPlacement_horiz v h (r := r.val - 1) (c := c.val) (by omega) c.isLt
        rwa [show 2 * (r.val - 1) + 2 = 2 * r.val by omega] at this
      by_cases hv : h c ⟨r.val - 1, by omega⟩ = true
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
      · fin_cases arc' <;> cases b' <;>
          (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hint, hmem, hv,
            Prod.ext_iff, Fin.ext_iff]; try omega)
    · have hr0 : r.val = 0 := by omega
      have hnot : (2 * c.val + 1, 2 * r.val) ∉ internalSides n (k + 1) := by
        rw [hr0]; exact not_mem_internalSides_north
      fin_cases arc' <;> cases b' <;>
        (simp [atSide, sideMate, S_oeis_a400778.midpoint, side, hr, hnot,
          Prod.ext_iff, Fin.ext_iff]; try omega)

def strandOf {n k : ℕ} (h : Fin (k + 1) → HMask n) : Flag n (k + 1) → Strand n k
  | (((r, c), arc), _) =>
    match arc with
    | ⟨0, _⟩ => (c, (r, false))
    | ⟨1, _⟩ => (c, (r, true))
    | ⟨2, _⟩ => (c, colPerm (h c) (r, false))
    | ⟨3, _⟩ => (c, colPerm (h c) (r, true))

def eastFlag {n k : ℕ} : Strand n k → Flag n (k + 1)
  | (c, (r, false)) => (((r, c), 0), true)
  | (c, (r, true)) => (((r, c), 1), false)

def westFlag {n k : ℕ} (h : Fin (k + 1) → HMask n) (s : Strand n k) : Flag n (k + 1) :=
  match (colPerm (h s.1)).symm s.2 with
  | (r, false) => (((r, s.1), 2), true)
  | (r, true) => (((r, s.1), 3), false)

lemma strandOf_eastFlag {n k : ℕ} (h : Fin (k + 1) → HMask n) (s : Strand n k) :
    strandOf h (eastFlag s) = s := by
  rcases s with ⟨c, r, b⟩
  cases b <;> rfl

lemma strandOf_westFlag {n k : ℕ} (h : Fin (k + 1) → HMask n) (s : Strand n k) :
    strandOf h (westFlag h s) = s := by
  rcases s with ⟨c, e⟩
  simp only [westFlag]
  generalize hw : (colPerm (h c)).symm e = w
  rcases w with ⟨r, b⟩
  have he : colPerm (h c) (r, b) = e := by rw [← hw, Equiv.apply_symm_apply]
  cases b <;> simp [strandOf, he]

lemma connected_alongArc {n k : ℕ} (p : Placement n (k + 1)) (a : Arc n (k + 1)) (b : Bool) :
    connected p (a, b) (a, !b) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, by cases b <;> simp⟩)

lemma connected_sideMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (f : Flag n (k + 1)) :
    connected (toPlacement (v, h)) f (sideMate v h f) :=
  Relation.EqvGen.rel _ _ (Or.inr ((atSide_iff_eq_sideMate v h f _).mpr rfl))

lemma connected_to_eastFlag {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (f : Flag n (k + 1)) :
    connected (toPlacement (v, h)) f (eastFlag (strandOf h f)) := by
  set p := toPlacement (v, h)
  rcases f with ⟨⟨⟨r, c⟩, arc⟩, b⟩
  fin_cases arc
  · cases b
    · exact connected_alongArc p ((r, c), 0) false
    · exact Relation.EqvGen.refl _
  · cases b
    · exact Relation.EqvGen.refl _
    · exact connected_alongArc p ((r, c), 1) true
  · have hstep : connected p (((r, c), 2), false) (eastFlag (c, colPerm (h c) (r, false))) := by
      have h1 := connected_sideMate v h (((r, c), 2), false)
      simp only [sideMate, colPerm, Equiv.coe_fn_mk, colPermFun] at h1 ⊢
      by_cases hr : r.val + 1 < n
      · simp only [hr, ↓reduceDIte] at h1 ⊢
        cases hv : h c ⟨r.val, by omega⟩
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, eastFlag] at h1 ⊢
          exact Relation.EqvGen.trans _ _ _ h1 (connected_alongArc p _ false)
        · simp only [hv, ↓reduceIte, eastFlag] at h1 ⊢
          exact Relation.EqvGen.trans _ _ _ h1 (connected_alongArc p _ true)
      · simp only [hr, ↓reduceDIte, eastFlag] at h1 ⊢
        exact Relation.EqvGen.trans _ _ _ h1 (connected_alongArc p _ true)
    cases b
    · exact hstep
    · exact Relation.EqvGen.trans _ _ _ (connected_alongArc p ((r, c), 2) true) hstep
  · have hstep : connected p (((r, c), 3), true) (eastFlag (c, colPerm (h c) (r, true))) := by
      have h1 := connected_sideMate v h (((r, c), 3), true)
      simp only [sideMate, colPerm, Equiv.coe_fn_mk, colPermFun] at h1 ⊢
      by_cases hr : 0 < r.val
      · simp only [hr, ↓reduceDIte] at h1 ⊢
        cases hv : h c ⟨r.val - 1, by omega⟩
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, eastFlag] at h1 ⊢
          exact Relation.EqvGen.trans _ _ _ h1 (connected_alongArc p _ true)
        · simp only [hv, ↓reduceIte, eastFlag] at h1 ⊢
          exact Relation.EqvGen.trans _ _ _ h1 (connected_alongArc p _ false)
      · simp only [hr, ↓reduceDIte, eastFlag] at h1 ⊢
        exact Relation.EqvGen.trans _ _ _ h1 (connected_alongArc p _ false)
    cases b
    · exact Relation.EqvGen.trans _ _ _ (connected_alongArc p ((r, c), 3) false) hstep
    · exact hstep

lemma strandOf_sideMate_step {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (f : Flag n (k + 1)) :
    strandOf h (sideMate v h f) = strandOf h f ∨
    strandOf h (sideMate v h f) = eastMate v h (strandOf h f) ∨
    strandOf h (sideMate v h f) = westMate v h (strandOf h f) := by
  rcases f with ⟨⟨⟨r, c⟩, arc⟩, b⟩
  fin_cases arc <;> cases b
  · left
    simp only [sideMate]
    by_cases hr : 0 < r.val
    · simp only [hr, ↓reduceDIte]
      cases hv : h c ⟨r.val - 1, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun]
        have hlt : r.val - 1 + 1 < n := by omega
        simp only [hlt, ↓reduceDIte, hv, Bool.false_eq_true, ↓reduceIte]
        ext <;> simp; omega
      · simp only [↓reduceIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun, hr, ↓reduceDIte, hv,
          ↓reduceIte]
    · simp only [hr, ↓reduceDIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun]
  · right; left
    simp only [sideMate]
    by_cases hc : c.val < k
    · simp only [hc, ↓reduceDIte]
      cases hv : v ⟨c.val, hc⟩ r <;> simp [strandOf, eastMate, hc, hv]
    · simp only [hc, ↓reduceDIte, strandOf, eastMate, Bool.not_false]
  · right; left
    simp only [sideMate]
    by_cases hc : c.val < k
    · simp only [hc, ↓reduceDIte]
      cases hv : v ⟨c.val, hc⟩ r <;> simp [strandOf, eastMate, hc, hv]
    · simp only [hc, ↓reduceDIte, strandOf, eastMate, Bool.not_true]
  · left
    simp only [sideMate]
    by_cases hr : r.val + 1 < n
    · simp only [hr, ↓reduceDIte]
      cases hv : h c ⟨r.val, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun]
        have hpos : 0 < r.val + 1 := Nat.succ_pos _
        simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, hv, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun, hr, ↓reduceDIte, hv,
          ↓reduceIte]
    · simp only [hr, ↓reduceDIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun]
  · left
    simp only [sideMate]
    by_cases hr : r.val + 1 < n
    · simp only [hr, ↓reduceDIte]
      cases hv : h c ⟨r.val, by omega⟩ <;>
        simp [strandOf, colPerm, colPermFun, hr, hv]
    · simp only [hr, ↓reduceDIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun]
  · right; right
    simp only [sideMate]
    by_cases hc : 0 < c.val
    · simp only [hc, ↓reduceDIte]
      cases hv : v ⟨c.val - 1, by omega⟩ r <;>
        simp [strandOf, westMate, Equiv.symm_apply_apply, hc, hv]
    · simp only [hc, ↓reduceDIte, strandOf, westMate, Equiv.symm_apply_apply, Bool.not_false]
  · right; right
    simp only [sideMate]
    by_cases hc : 0 < c.val
    · simp only [hc, ↓reduceDIte]
      cases hv : v ⟨c.val - 1, by omega⟩ r <;>
        simp [strandOf, westMate, Equiv.symm_apply_apply, hc, hv]
    · simp only [hc, ↓reduceDIte, strandOf, westMate, Equiv.symm_apply_apply, Bool.not_true]
  · left
    simp only [sideMate]
    by_cases hr : 0 < r.val
    · simp only [hr, ↓reduceDIte]
      cases hv : h c ⟨r.val - 1, by omega⟩ <;>
        simp [strandOf, colPerm, colPermFun, hr, hv]
    · simp only [hr, ↓reduceDIte, strandOf, colPerm, Equiv.coe_fn_mk, colPermFun]

lemma eastMate_eq_next_or_prev {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (s : Strand n k) :
    eastMate v h s = nextStrand v h s ∨ eastMate v h s = (nextStrand v h).symm s := by
  simp only [nextStrand, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, nextStrandFun, prevStrandFun]
  cases goesEast s.1 s.2 <;> simp

lemma westMate_eq_next_or_prev {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (s : Strand n k) :
    westMate v h s = nextStrand v h s ∨ westMate v h s = (nextStrand v h).symm s := by
  simp only [nextStrand, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, nextStrandFun, prevStrandFun]
  cases goesEast s.1 s.2 <;> simp

lemma connected_eastFlag_eastMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (s : Strand n k) :
    connected (toPlacement (v, h)) (eastFlag s) (eastFlag (eastMate v h s)) := by
  have h1 := connected_sideMate v h (eastFlag s)
  have h2 := connected_to_eastFlag v h (sideMate v h (eastFlag s))
  suffices hst : strandOf h (sideMate v h (eastFlag s)) = eastMate v h s by
    rw [hst] at h2
    exact Relation.EqvGen.trans _ _ _ h1 h2
  rcases s with ⟨c, r, b⟩
  cases b
  · simp only [eastFlag, sideMate]
    by_cases hc : c.val < k
    · simp only [hc, ↓reduceDIte]
      by_cases hv : v ⟨c.val, hc⟩ r = true <;> simp [strandOf, eastMate, hc, hv]
    · simp only [hc, ↓reduceDIte, strandOf, eastMate, Bool.not_false]
  · simp only [eastFlag, sideMate]
    by_cases hc : c.val < k
    · simp only [hc, ↓reduceDIte]
      by_cases hv : v ⟨c.val, hc⟩ r = true <;> simp [strandOf, eastMate, hc, hv]
    · simp only [hc, ↓reduceDIte, strandOf, eastMate, Bool.not_true]

lemma connected_eastFlag_westMate {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (s : Strand n k) :
    connected (toPlacement (v, h)) (eastFlag s) (eastFlag (westMate v h s)) := by
  have h0 : connected (toPlacement (v, h)) (westFlag h s) (eastFlag s) := by
    have := connected_to_eastFlag v h (westFlag h s)
    rwa [strandOf_westFlag] at this
  have h1 := connected_sideMate v h (westFlag h s)
  have h2 := connected_to_eastFlag v h (sideMate v h (westFlag h s))
  suffices hst : strandOf h (sideMate v h (westFlag h s)) = westMate v h s by
    rw [hst] at h2
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h0)
      (Relation.EqvGen.trans _ _ _ h1 h2)
  rcases s with ⟨c, e⟩
  simp only [westFlag, westMate]
  generalize hw : (colPerm (h c)).symm e = w
  rcases w with ⟨r, b⟩
  cases b
  · simp only [sideMate]
    by_cases hc : 0 < c.val
    · simp only [hc, ↓reduceDIte]
      by_cases hv : v ⟨c.val - 1, by omega⟩ r = true <;> simp [strandOf, hv]
    · simp only [hc, ↓reduceDIte, strandOf, Bool.not_false]
  · simp only [sideMate]
    by_cases hc : 0 < c.val
    · simp only [hc, ↓reduceDIte]
      by_cases hv : v ⟨c.val - 1, by omega⟩ r = true <;> simp [strandOf, hv]
    · simp only [hc, ↓reduceDIte, strandOf, Bool.not_true]

lemma singleLoop_iff_isSingleCycle {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n) :
    singleLoop (toPlacement (v, h)) ↔ IsSingleCycle (nextStrand v h) := by
  set p := toPlacement (v, h)
  set F := nextStrand v h
  constructor
  · rintro ⟨⟨f0⟩, hconn⟩
    refine ⟨⟨strandOf h f0⟩, fun s1 s2 => ?_⟩
    rw [← eqvGen_perm_iff F s1 s2]
    have hfg : connected p (eastFlag s1) (eastFlag s2) := hconn _ _
    have hmap : ∀ f g : Flag n (k + 1), connected p f g →
        Relation.EqvGen (fun a b => b = F a) (strandOf h f) (strandOf h g) := by
      intro f g hrel
      induction hrel with
      | rel a b hab =>
        rcases hab with ⟨ha1, _⟩ | hat
        · have : strandOf h a = strandOf h b := by
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; subst ha1; rfl
          rw [this]; exact Relation.EqvGen.refl _
        · rw [atSide_iff_eq_sideMate] at hat
          subst hat
          rcases strandOf_sideMate_step v h a with heq | he | hw
          · rw [heq]; exact Relation.EqvGen.refl _
          · rw [he]
            rcases eastMate_eq_next_or_prev v h (strandOf h a) with h1 | h2
            · exact Relation.EqvGen.rel _ _ h1
            · rw [h2]
              exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Equiv.apply_symm_apply F _).symm)
          · rw [hw]
            rcases westMate_eq_next_or_prev v h (strandOf h a) with h1 | h2
            · exact Relation.EqvGen.rel _ _ h1
            · rw [h2]
              exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Equiv.apply_symm_apply F _).symm)
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have := hmap _ _ hfg
    rwa [strandOf_eastFlag, strandOf_eastFlag] at this
  · rintro ⟨⟨s0⟩, hcyc⟩
    refine ⟨⟨eastFlag s0⟩, fun f g => ?_⟩
    have hf := connected_to_eastFlag v h f
    have hg := connected_to_eastFlag v h g
    have hstep : ∀ s : Strand n k, connected p (eastFlag s) (eastFlag (F s)) := by
      intro s
      simp only [F, nextStrand, Equiv.coe_fn_mk, nextStrandFun]
      cases goesEast s.1 s.2
      · exact connected_eastFlag_westMate v h s
      · exact connected_eastFlag_eastMate v h s
    have hiter : ∀ m s, connected p (eastFlag s) (eastFlag (F^[m] s)) := by
      intro m
      induction m with
      | zero => intro s; exact Relation.EqvGen.refl _
      | succ m ih =>
        intro s
        rw [Function.iterate_succ_apply']
        exact Relation.EqvGen.trans _ _ _ (ih s) (hstep _)
    rcases hcyc (strandOf h f) (strandOf h g) with ⟨m, hm⟩
    have hmid : connected p (eastFlag (strandOf h f)) (eastFlag (strandOf h g)) := by
      rw [← hm]; exact hiter m _
    exact Relation.EqvGen.trans _ _ _ hf (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ hg))

/-! ### Section 4: Column permutations, cutStep, and first-return induction -/

def piEvenFun {n : ℕ} (hm : HMask n) (r : Fin n) : Fin n :=
  if r.val % 2 = 0 then
    if hr : r.val + 1 < n then
      if hm ⟨r.val, by omega⟩ then r else ⟨r.val + 1, hr⟩
    else r
  else
    if hr : 0 < r.val then
      if hm ⟨r.val - 1, by omega⟩ then r else ⟨r.val - 1, by omega⟩
    else r

def piOddFun {n : ℕ} (hm : HMask n) (r : Fin n) : Fin n :=
  if r.val % 2 = 1 then
    if hr : r.val + 1 < n then
      if hm ⟨r.val, by omega⟩ then r else ⟨r.val + 1, hr⟩
    else r
  else
    if hr : 0 < r.val then
      if hm ⟨r.val - 1, by omega⟩ then r else ⟨r.val - 1, by omega⟩
    else r

lemma piEvenFun_invol {n : ℕ} (hm : HMask n) (r : Fin n) :
    piEvenFun hm (piEvenFun hm r) = r := by
  by_cases hmod : r.val % 2 = 0
  · by_cases hr : r.val + 1 < n
    · by_cases hv : hm ⟨r.val, by omega⟩ = true
      · have h1 : piEvenFun hm r = r := by simp [piEvenFun, hmod, hr, hv]
        rw [h1, h1]
      · have h1 : piEvenFun hm r = ⟨r.val + 1, hr⟩ := by simp [piEvenFun, hmod, hr, hv]
        rw [h1]
        have hmod1 : (r.val + 1) % 2 ≠ 0 := by omega
        have hpos : 0 < r.val + 1 := Nat.succ_pos _
        simp [piEvenFun, hmod1, hpos, hv]
    · have h1 : piEvenFun hm r = r := by simp [piEvenFun, hmod, hr]
      rw [h1, h1]
  · by_cases hr : 0 < r.val
    · by_cases hv : hm ⟨r.val - 1, by omega⟩ = true
      · have h1 : piEvenFun hm r = r := by simp [piEvenFun, hmod, hr, hv]
        rw [h1, h1]
      · have h1 : piEvenFun hm r = ⟨r.val - 1, by omega⟩ := by simp [piEvenFun, hmod, hr, hv]
        rw [h1]
        have hmod1 : (r.val - 1) % 2 = 0 := by omega
        have hlt : r.val - 1 + 1 < n := by omega
        simp only [piEvenFun, hmod1, ↓reduceIte, hlt, ↓reduceDIte, hv]
        ext; simp; omega
    · have h1 : piEvenFun hm r = r := by simp [piEvenFun, hmod, hr]
      rw [h1, h1]

lemma piOddFun_invol {n : ℕ} (hm : HMask n) (r : Fin n) :
    piOddFun hm (piOddFun hm r) = r := by
  by_cases hmod : r.val % 2 = 1
  · by_cases hr : r.val + 1 < n
    · by_cases hv : hm ⟨r.val, by omega⟩ = true
      · have h1 : piOddFun hm r = r := by simp [piOddFun, hmod, hr, hv]
        rw [h1, h1]
      · have h1 : piOddFun hm r = ⟨r.val + 1, hr⟩ := by simp [piOddFun, hmod, hr, hv]
        rw [h1]
        have hmod1 : (r.val + 1) % 2 ≠ 1 := by omega
        have hpos : 0 < r.val + 1 := Nat.succ_pos _
        simp [piOddFun, hmod1, hpos, hv]
    · have h1 : piOddFun hm r = r := by simp [piOddFun, hmod, hr]
      rw [h1, h1]
  · by_cases hr : 0 < r.val
    · by_cases hv : hm ⟨r.val - 1, by omega⟩ = true
      · have h1 : piOddFun hm r = r := by simp [piOddFun, hmod, hr, hv]
        rw [h1, h1]
      · have h1 : piOddFun hm r = ⟨r.val - 1, by omega⟩ := by simp [piOddFun, hmod, hr, hv]
        rw [h1]
        have hmod1 : (r.val - 1) % 2 = 1 := by omega
        have hlt : r.val - 1 + 1 < n := by omega
        simp only [piOddFun, hmod1, ↓reduceIte, hlt, ↓reduceDIte, hv]
        ext; simp; omega
    · have h1 : piOddFun hm r = r := by simp [piOddFun, hmod, hr]
      rw [h1, h1]

def piEven {n : ℕ} (hm : HMask n) : Equiv.Perm (Fin n) where
  toFun := piEvenFun hm
  invFun := piEvenFun hm
  left_inv := piEvenFun_invol hm
  right_inv := piEvenFun_invol hm

def piOdd {n : ℕ} (hm : HMask n) : Equiv.Perm (Fin n) where
  toFun := piOddFun hm
  invFun := piOddFun hm
  left_inv := piOddFun_invol hm
  right_inv := piOddFun_invol hm

lemma piEven_inv {n : ℕ} (hm : HMask n) : (piEven hm)⁻¹ = piEven hm := rfl
lemma piOdd_inv {n : ℕ} (hm : HMask n) : (piOdd hm)⁻¹ = piOdd hm := rfl

def piEast {n : ℕ} (c : ℕ) (hm : HMask n) : Equiv.Perm (Fin n) :=
  if c % 2 = 0 then piOdd hm else piEven hm

def piWest {n : ℕ} (c : ℕ) (hm : HMask n) : Equiv.Perm (Fin n) :=
  if c % 2 = 0 then piEven hm else piOdd hm

def exitPort {n k : ℕ} (c : Fin (k + 1)) (r : Fin n) : Port n :=
  (r, (c.val + r.val) % 2 == 1)

def entryPort {n k : ℕ} (c : Fin (k + 1)) (r : Fin n) : Port n :=
  (r, (c.val + r.val) % 2 == 0)

lemma exitPort_ne_entryPort {n k : ℕ} (c : Fin (k + 1)) (r r' : Fin n) :
    exitPort c r ≠ entryPort c r' := by
  intro heq
  simp only [exitPort, entryPort, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, hb⟩
  have : ((c.val + r.val) % 2 == 1) ≠ ((c.val + r.val) % 2 == 0) := by
    cases h : (c.val + r.val) % 2 with
    | zero => decide
    | succ m =>
      have : m = 0 := by omega
      subst this; decide
  exact this hb

lemma flip_exitPort {n k : ℕ} (c : Fin (k + 1)) (r : Fin n) :
    ((exitPort c r).1, !(exitPort c r).2) = entryPort c r := by
  simp only [exitPort, entryPort, Prod.mk.injEq, true_and]
  cases h : (c.val + r.val) % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

lemma goesEast_exitPort {n k : ℕ} (c : Fin (k + 1)) (r : Fin n) :
    goesEast c (exitPort c r) = true := by
  simp only [goesEast, exitPort, portParity]
  cases hc : c.val % 2 with
  | zero =>
    cases hr : r.val % 2 with
    | zero =>
      have : (c.val + r.val) % 2 = 0 := by omega
      simp [this]
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      have : (c.val + r.val) % 2 = 1 := by omega
      simp [this]
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    cases hr : r.val % 2 with
    | zero =>
      have : (c.val + r.val) % 2 = 1 := by omega
      simp [this]
    | succ m' =>
      have hm' : m' = 0 := by omega
      subst hm'
      have : (c.val + r.val) % 2 = 0 := by omega
      simp [this]

lemma goesEast_entryPort {n k : ℕ} (c : Fin (k + 1)) (r : Fin n) :
    goesEast c (entryPort c r) = false := by
  rw [← flip_exitPort, goesEast_flip, goesEast_exitPort]; rfl

lemma port_eq_exit_or_entry {n k : ℕ} (c : Fin (k + 1)) (e : Port n) :
    e = exitPort c e.1 ∨ e = entryPort c e.1 := by
  rcases e with ⟨r, b⟩
  simp only [exitPort, entryPort, Prod.mk.injEq, true_and]
  cases h : (c.val + r.val) % 2 with
  | zero => cases b <;> simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    cases b <;> simp

lemma colPerm_entry_eq_exit {n k : ℕ} (c : Fin (k + 1)) (hm : HMask n) (r : Fin n) :
    colPerm hm (r, (c.val + r.val) % 2 == 0) = exitPort c (piEast c.val hm r) := by
  simp only [colPerm, Equiv.coe_fn_mk, exitPort, piEast]
  by_cases hcr : (c.val + r.val) % 2 = 0
  · have hcr_b : ((c.val + r.val) % 2 == 0) = true := by simp [hcr]
    rw [hcr_b]
    simp only [colPermFun]
    have hpe : (if c.val % 2 = 0 then piOdd hm else piEven hm) r =
        if hr : 0 < r.val then
          if hm ⟨r.val - 1, by omega⟩ then r else ⟨r.val - 1, by omega⟩
        else r := by
      by_cases hc : c.val % 2 = 0
      · have hr0 : r.val % 2 ≠ 1 := by omega
        simp [hc, piOdd, piOddFun, hr0]
      · have hr0 : r.val % 2 ≠ 0 := by omega
        simp [hc, piEven, piEvenFun, hr0]
    rw [hpe]
    by_cases hr : 0 < r.val
    · simp only [hr, ↓reduceDIte]
      cases hv : hm ⟨r.val - 1, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        have : (c.val + (r.val - 1)) % 2 = 1 := by omega
        simp [this]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        simp [hcr]
    · simp only [hr, ↓reduceDIte, Prod.mk.injEq, true_and]
      simp [hcr]
  · have hcr1 : (c.val + r.val) % 2 = 1 := by omega
    have hcr_b : ((c.val + r.val) % 2 == 0) = false := by simp [hcr1]
    rw [hcr_b]
    simp only [colPermFun]
    have hpe : (if c.val % 2 = 0 then piOdd hm else piEven hm) r =
        if hr : r.val + 1 < n then
          if hm ⟨r.val, by omega⟩ then r else ⟨r.val + 1, hr⟩
        else r := by
      by_cases hc : c.val % 2 = 0
      · have hr1 : r.val % 2 = 1 := by omega
        simp [hc, piOdd, piOddFun, hr1]
      · have hr0 : r.val % 2 = 0 := by omega
        simp [hc, piEven, piEvenFun, hr0]
    rw [hpe]
    by_cases hr : r.val + 1 < n
    · simp only [hr, ↓reduceDIte]
      cases hv : hm ⟨r.val, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        have : (c.val + (r.val + 1)) % 2 = 0 := by omega
        simp [this]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        simp [hcr1]
    · simp only [hr, ↓reduceDIte, Prod.mk.injEq, true_and]
      simp [hcr1]

lemma colPerm_symm_entry_eq {n k : ℕ} (c : Fin (k + 1)) (hm : HMask n) (r : Fin n) :
    (colPerm hm).symm (entryPort c r) =
      (piWest c.val hm r, (c.val + (piWest c.val hm r).val) % 2 == 1) := by
  simp only [colPerm, Equiv.coe_fn_symm_mk, entryPort, piWest]
  by_cases hcr : (c.val + r.val) % 2 = 0
  · have hcr_b : ((c.val + r.val) % 2 == 0) = true := by simp [hcr]
    rw [hcr_b]
    simp only [colPermInvFun]
    have hpw : (if c.val % 2 = 0 then piEven hm else piOdd hm) r =
        if hr : r.val + 1 < n then
          if hm ⟨r.val, by omega⟩ then r else ⟨r.val + 1, hr⟩
        else r := by
      by_cases hc : c.val % 2 = 0
      · have hr0 : r.val % 2 = 0 := by omega
        simp [hc, piEven, piEvenFun, hr0]
      · have hr1 : r.val % 2 = 1 := by omega
        simp [hc, piOdd, piOddFun, hr1]
    rw [hpw]
    by_cases hr : r.val + 1 < n
    · simp only [hr, ↓reduceDIte]
      cases hv : hm ⟨r.val, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        have : (c.val + (r.val + 1)) % 2 = 1 := by omega
        simp [this]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        simp [hcr]
    · simp only [hr, ↓reduceDIte, Prod.mk.injEq, true_and]
      simp [hcr]
  · have hcr1 : (c.val + r.val) % 2 = 1 := by omega
    have hcr_b : ((c.val + r.val) % 2 == 0) = false := by simp [hcr1]
    rw [hcr_b]
    simp only [colPermInvFun]
    have hpw : (if c.val % 2 = 0 then piEven hm else piOdd hm) r =
        if hr : 0 < r.val then
          if hm ⟨r.val - 1, by omega⟩ then r else ⟨r.val - 1, by omega⟩
        else r := by
      by_cases hc : c.val % 2 = 0
      · have hr0 : r.val % 2 ≠ 0 := by omega
        simp [hc, piEven, piEvenFun, hr0]
      · have hr1 : r.val % 2 ≠ 1 := by omega
        simp [hc, piOdd, piOddFun, hr1]
    rw [hpw]
    by_cases hr : 0 < r.val
    · simp only [hr, ↓reduceDIte]
      cases hv : hm ⟨r.val - 1, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        have : (c.val + (r.val - 1)) % 2 = 0 := by omega
        simp [this]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        simp [hcr1]
    · simp only [hr, ↓reduceDIte, Prod.mk.injEq, true_and]
      simp [hcr1]

def firstFalseAux {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    ℕ → Fin n → Option (Fin n)
  | 0, _ => none
  | fuel + 1, x => if vm x then firstFalseAux σ vm fuel (σ x) else some x

lemma firstFalseAux_eq_some_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    ∀ (fuel : ℕ) (x u : Fin n),
      firstFalseAux σ vm fuel x = some u ↔
      ∃ t < fuel, σ^[t] x = u ∧ vm u = false ∧ ∀ j < t, vm (σ^[j] x) = true
  | 0, x, u => by simp [firstFalseAux]
  | fuel + 1, x, u => by
    simp only [firstFalseAux]
    cases hv : vm x
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨0, Nat.succ_pos _, rfl, hv, fun j hj => by omega⟩
      · rintro ⟨t, _, ht, _, hall⟩
        cases t with
        | zero => exact ht
        | succ t' =>
          have := hall 0 (Nat.succ_pos _)
          simp [hv] at this
    · simp only [↓reduceIte, firstFalseAux_eq_some_iff σ vm fuel (σ x) u]
      constructor
      · rintro ⟨t, ht, hst, hu, hall⟩
        refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, hu, fun j hj => ?_⟩
        · rw [Function.iterate_succ_apply]; exact hst
        · cases j with
          | zero => exact hv
          | succ j' =>
            rw [Function.iterate_succ_apply]
            exact hall j' (by omega)
      · rintro ⟨t, ht, hst, hu, hall⟩
        cases t with
        | zero =>
          simp only [Function.iterate_zero_apply] at hst
          subst hst; simp [hv] at hu
        | succ t' =>
          refine ⟨t', by omega, ?_, hu, fun j hj => ?_⟩
          · rw [← Function.iterate_succ_apply]; exact hst
          · have := hall (j + 1) (by omega)
            rwa [Function.iterate_succ_apply] at this

def noAllTrueCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) : Bool :=
  (List.finRange n).all fun x => (firstFalseAux σ vm n x).isSome

lemma exists_false_iff_isSome {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) (x : Fin n) :
    (∃ t : ℕ, vm (σ^[t] x) = false) ↔ (firstFalseAux σ vm n x).isSome = true := by
  constructor
  · intro hex
    classical
    let t0 := Nat.find hex
    have ht0_spec : vm (σ^[t0] x) = false := Nat.find_spec hex
    have ht0_min : ∀ j < t0, vm (σ^[j] x) = true := by
      intro j hj
      have hne := Nat.find_min hex hj
      cases h : vm (σ^[j] x)
      · exact False.elim (hne h)
      · rfl
    have ht0_lt : t0 < n := by
      by_contra hge
      push Not at hge
      have hnot_inj : ¬ Function.Injective (fun i : Fin (n + 1) => σ^[i.val] x) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨a, b, hab, hne_ab⟩
      have hdiff : ∀ p q : Fin (n + 1), σ^[p.val] x = σ^[q.val] x → p.val < q.val → False := by
        intro p q hpq hlt
        have h1 : σ^[p.val] (σ^[q.val - p.val] x) = σ^[p.val] x := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt), hpq.symm]
        have h2 : σ^[q.val - p.val] x = x := (σ.injective.iterate p.val) h1
        have hd_pos : 0 < q.val - p.val := by omega
        have hd_le : q.val - p.val ≤ n := by omega
        have hmod_lt : t0 % (q.val - p.val) < t0 := by
          have := Nat.mod_lt t0 hd_pos
          omega
        have hmod_eq := iterate_mod_eq σ x (q.val - p.val) hd_pos h2 t0
        have htrue := ht0_min (t0 % (q.val - p.val)) hmod_lt
        rw [← hmod_eq, ht0_spec] at htrue
        simp at htrue
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · exact hdiff a b hab hlt
      · exact hdiff b a hab.symm hgt
    have hsome : firstFalseAux σ vm n x = some (σ^[t0] x) :=
      (firstFalseAux_eq_some_iff σ vm n x _).mpr ⟨t0, ht0_lt, rfl, ht0_spec, ht0_min⟩
    simp [hsome]
  · intro his
    rcases Option.isSome_iff_exists.mp his with ⟨u, hu⟩
    rcases (firstFalseAux_eq_some_iff σ vm n x u).mp hu with ⟨t, _, rfl, hvf, _⟩
    exact ⟨t, hvf⟩

lemma noAllTrueCycle_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    noAllTrueCycle σ vm = true ↔ ∀ x : Fin n, ∃ t : ℕ, vm (σ^[t] x) = false := by
  simp only [noAllTrueCycle, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h x; exact (exists_false_iff_isSome σ vm x).mpr (h x)
  · intro h x; exact (exists_false_iff_isSome σ vm x).mp (h x)

lemma noAllTrueCycle_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    noAllTrueCycle σ⁻¹ vm = noAllTrueCycle σ vm := by
  apply Bool.eq_iff_iff.mpr
  rw [noAllTrueCycle_iff, noAllTrueCycle_iff]
  constructor
  · intro h x
    rcases h x with ⟨t, ht⟩
    set y := ((σ⁻¹ : Equiv.Perm (Fin n)))^[t] x with hy_def
    have hy : σ^[t] y = x := (perm_inv_iterate_eq_iff σ t x y).mp rfl
    rcases perm_reach_symm σ ⟨t, hy⟩ with ⟨m, hm⟩
    exact ⟨m, by rwa [hm]⟩
  · intro h x
    rcases h x with ⟨t, ht⟩
    set y := σ^[t] x with hy_def
    rcases perm_reach_symm σ ⟨t, rfl⟩ with ⟨m, hm⟩
    have hinv : ((σ⁻¹ : Equiv.Perm (Fin n)))^[m] x = y :=
      (perm_inv_iterate_eq_iff σ m x y).mpr hm
    exact ⟨m, by rwa [hinv]⟩

def cutFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) (r : Fin n) : Fin n :=
  if vm r then r else (firstFalseAux σ vm n (σ r)).getD r

lemma cutFun_spec {n : ℕ} {σ : Equiv.Perm (Fin n)} {vm : VMask n}
    (hno : noAllTrueCycle σ vm = true) {r : Fin n} (hvr : vm r = false) :
    ∃ t < n, σ^[t + 1] r = cutFun σ vm r ∧ vm (cutFun σ vm r) = false ∧
      ∀ j, 1 ≤ j → j ≤ t → vm (σ^[j] r) = true := by
  have hex := (noAllTrueCycle_iff σ vm).mp hno (σ r)
  have his := (exists_false_iff_isSome σ vm (σ r)).mp hex
  rcases Option.isSome_iff_exists.mp his with ⟨u, hu⟩
  rcases (firstFalseAux_eq_some_iff σ vm n (σ r) u).mp hu with ⟨t, ht, hst, hvu, hall⟩
  have hcut : cutFun σ vm r = u := by simp [cutFun, hvr, hu]
  rw [hcut]
  refine ⟨t, ht, ?_, hvu, fun j hj1 hj2 => ?_⟩
  · rw [Function.iterate_succ_apply]; exact hst
  · have h1 : j = (j - 1) + 1 := by omega
    rw [h1, Function.iterate_succ_apply]
    exact hall (j - 1) (by omega)

lemma cutFun_inv_left {n : ℕ} {σ : Equiv.Perm (Fin n)} {vm : VMask n}
    (hno : noAllTrueCycle σ vm = true) (r : Fin n) :
    cutFun σ⁻¹ vm (cutFun σ vm r) = r := by
  cases hvr : vm r
  · rcases cutFun_spec hno hvr with ⟨t, ht, hst, hvu, hall⟩
    set u := cutFun σ vm r
    have hsome : firstFalseAux σ⁻¹ vm n (σ⁻¹ u) = some r := by
      rw [firstFalseAux_eq_some_iff]
      refine ⟨t, ht, ?_, hvr, fun j hj => ?_⟩
      · rw [← Function.iterate_succ_apply (f := (σ⁻¹ : Equiv.Perm (Fin n)))]
        exact (perm_inv_iterate_eq_iff σ (t + 1) u r).mpr hst
      · rw [← Function.iterate_succ_apply (f := (σ⁻¹ : Equiv.Perm (Fin n)))]
        have hstep : ((σ⁻¹ : Equiv.Perm (Fin n)))^[j + 1] u = σ^[t - j] r := by
          rw [perm_inv_iterate_eq_iff, ← Function.iterate_add_apply,
            show j + 1 + (t - j) = t + 1 by omega]
          exact hst
        rw [hstep]
        exact hall (t - j) (by omega) (by omega)
    simp only [cutFun, hvu, Bool.false_eq_true, ↓reduceIte]
    rw [hsome]
    rfl
  · simp [cutFun, hvr]

def cutStep {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) : Option (Equiv.Perm (Fin n)) :=
  if h : noAllTrueCycle σ vm = true then
    some {
      toFun := cutFun σ vm
      invFun := cutFun σ⁻¹ vm
      left_inv := cutFun_inv_left h
      right_inv := fun r => by
        have hinv : noAllTrueCycle σ⁻¹ vm = true := by rwa [noAllTrueCycle_inv]
        simpa using cutFun_inv_left hinv r
    }
  else none

lemma cutStep_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    cutStep σ⁻¹ vm = (cutStep σ vm).map Inv.inv := by
  simp only [cutStep, noAllTrueCycle_inv]
  by_cases h : noAllTrueCycle σ vm = true
  · simp only [h, ↓reduceDIte, Option.map_some, Option.some.injEq]
    ext r
    rfl
  · simp [h]

def emb {n k : ℕ} : Strand n k ↪ Strand n (k + 1) where
  toFun := fun x => (x.1.castSucc, x.2)
  inj' := by
    rintro ⟨c1, e1⟩ ⟨c2, e2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.castSucc_injective _ h.1) h.2

@[simp] lemma emb_apply {n k : ℕ} (x : Strand n k) : emb x = (x.1.castSucc, x.2) := rfl

def exitEmb {n : ℕ} (k : ℕ) : Fin n ↪ Strand n k where
  toFun := fun r => (Fin.last k, exitPort (Fin.last k) r)
  inj' := by
    intro r1 r2 h
    simp only [exitPort, Prod.mk.injEq] at h
    exact h.2.1

@[simp] lemma exitEmb_apply {n : ℕ} (k : ℕ) (r : Fin n) :
    exitEmb k r = (Fin.last k, exitPort (Fin.last k) r) := rfl

def entryOf {n : ℕ} (k : ℕ) (r : Fin n) : Strand n k :=
  (Fin.last k, entryPort (Fin.last k) r)

lemma emb_ne_exitEmb {n k : ℕ} (x : Strand n k) (r : Fin n) :
    emb x ≠ exitEmb (k + 1) r := by
  intro h
  have hc := congrArg (fun s => s.1.val) h
  simp only [emb_apply, exitEmb_apply, Fin.val_castSucc, Fin.val_last] at hc
  omega

lemma emb_ne_entryOf {n k : ℕ} (x : Strand n k) (r : Fin n) :
    emb x ≠ entryOf (k + 1) r := by
  intro h
  have hc := congrArg (fun s => s.1.val) h
  simp only [emb_apply, entryOf, Fin.val_castSucc, Fin.val_last] at hc
  omega

lemma strand_succ_cases {n k : ℕ} (y : Strand n (k + 1)) :
    (∃ x : Strand n k, y = emb x) ∨ (∃ r : Fin n, y = exitEmb (k + 1) r) ∨
      (∃ r : Fin n, y = entryOf (k + 1) r) := by
  rcases y with ⟨c, e⟩
  by_cases hc : c.val < k + 1
  · left
    refine ⟨(⟨c.val, hc⟩, e), ?_⟩
    simp only [emb_apply, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, and_self]
  · have hcl : c = Fin.last (k + 1) := by ext; simp; omega
    subst hcl
    rcases port_eq_exit_or_entry (Fin.last (k + 1)) e with he | he
    · right; left; exact ⟨e.1, by simp only [exitEmb_apply, Prod.mk.injEq, true_and]; exact he⟩
    · right; right; exact ⟨e.1, by simp only [entryOf, Prod.mk.injEq, true_and]; exact he⟩

lemma nextStrand_exitEmb_eq_entryOf {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (r : Fin n) :
    nextStrand v h (exitEmb k r) = entryOf k r := by
  simp only [nextStrand, Equiv.coe_fn_mk, nextStrandFun, exitEmb_apply,
    goesEast_exitPort, ↓reduceIte, eastMate, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
    flip_exitPort, entryOf]

lemma nextStrand_snoc_interior {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) (x : Strand n k) (hx : ∀ r, x ≠ exitEmb k r) :
    nextStrand (Fin.snoc v vm) (Fin.snoc h hm) (emb x) = emb (nextStrand v h x) := by
  rcases x with ⟨c, e⟩
  have hge_eq : goesEast c.castSucc e = goesEast c e := by
    simp [goesEast]
  simp only [nextStrand, Equiv.coe_fn_mk, nextStrandFun, emb_apply, hge_eq]
  cases hge : goesEast c e
  · simp only [Bool.false_eq_true, ↓reduceIte, westMate]
    have hhc : Fin.snoc (α := fun _ => HMask n) h hm c.castSucc = h c := by simp
    simp only [hhc, Fin.val_castSucc]
    by_cases hc : 0 < c.val
    · simp only [hc, ↓reduceDIte]
      have hvc : Fin.snoc (α := fun _ => VMask n) v vm ⟨c.val - 1, by omega⟩ =
          v ⟨c.val - 1, by omega⟩ := by
        change Fin.snoc (α := fun _ => VMask n) v vm (⟨c.val - 1, by omega⟩ : Fin k).castSucc = _
        rw [Fin.snoc_castSucc]
      rw [hvc]
      cases v ⟨c.val - 1, by omega⟩ ((colPerm (h c)).symm e).1 <;> rfl
    · simp only [hc, ↓reduceDIte]
  · simp only [↓reduceIte, eastMate, Fin.val_castSucc]
    have hck : c.val < k := by
      by_contra hge_k
      have hcl : c = Fin.last k := by ext; simp; omega
      subst hcl
      rcases port_eq_exit_or_entry (Fin.last k) e with he | he
      · exact hx e.1 (by simp only [exitEmb_apply, Prod.mk.injEq, true_and]; exact he)
      · rw [he, goesEast_entryPort] at hge; simp at hge
    have hck1 : c.val < k + 1 := by omega
    simp only [hck, hck1, ↓reduceDIte]
    have hvc : Fin.snoc (α := fun _ => VMask n) v vm ⟨c.val, hck1⟩ = v ⟨c.val, hck⟩ := by
      change Fin.snoc (α := fun _ => VMask n) v vm (⟨c.val, hck⟩ : Fin k).castSucc = _
      rw [Fin.snoc_castSucc]
    have hhc1 : Fin.snoc (α := fun _ => HMask n) h hm ⟨c.val + 1, by omega⟩ =
        h ⟨c.val + 1, by omega⟩ := by
      change Fin.snoc (α := fun _ => HMask n) h hm (⟨c.val + 1, by omega⟩ : Fin (k + 1)).castSucc = _
      rw [Fin.snoc_castSucc]
    rw [hvc, hhc1]
    cases v ⟨c.val, hck⟩ e.1 <;> rfl

lemma nextStrand_snoc_exit_old_true {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) {r : Fin n} (hvr : vm r = true) :
    nextStrand (Fin.snoc v vm) (Fin.snoc h hm) (emb (exitEmb k r)) =
      emb (nextStrand v h (exitEmb k r)) := by
  rw [nextStrand_exitEmb_eq_entryOf]
  simp only [nextStrand, Equiv.coe_fn_mk, nextStrandFun, emb_apply, exitEmb_apply]
  have hge : goesEast (Fin.last k).castSucc (exitPort (Fin.last k) r) = true := by
    simpa [goesEast] using goesEast_exitPort (Fin.last k) r
  simp only [hge, ↓reduceIte, eastMate, Fin.val_castSucc, Fin.val_last, lt_add_iff_pos_right,
    Nat.zero_lt_one, ↓reduceDIte]
  have hv_last : Fin.snoc (α := fun _ => VMask n) v vm ⟨k, Nat.lt_succ_self k⟩ = vm := by
    change Fin.snoc (α := fun _ => VMask n) v vm (Fin.last k) = vm; simp
  rw [hv_last]
  simp only [exitPort, hvr, ↓reduceIte, entryOf, entryPort, Fin.val_last, Prod.mk.injEq, true_and]
  cases hm_mod : (k + r.val) % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

lemma nextStrand_snoc_exit_old_false {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) {r : Fin n} (hvr : vm r = false) :
    nextStrand (Fin.snoc v vm) (Fin.snoc h hm) (emb (exitEmb k r)) =
      exitEmb (k + 1) (piEast (k + 1) hm r) := by
  simp only [nextStrand, Equiv.coe_fn_mk, nextStrandFun, emb_apply, exitEmb_apply]
  have hge : goesEast (Fin.last k).castSucc (exitPort (Fin.last k) r) = true := by
    simpa [goesEast] using goesEast_exitPort (Fin.last k) r
  simp only [hge, ↓reduceIte, eastMate, Fin.val_castSucc, Fin.val_last, lt_add_iff_pos_right,
    Nat.zero_lt_one, ↓reduceDIte]
  have hv_last : Fin.snoc (α := fun _ => VMask n) v vm ⟨k, Nat.lt_succ_self k⟩ = vm := by
    change Fin.snoc (α := fun _ => VMask n) v vm (Fin.last k) = vm; simp
  have hh_last : Fin.snoc (α := fun _ => HMask n) h hm ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = hm := by
    change Fin.snoc (α := fun _ => HMask n) h hm (Fin.last (k + 1)) = hm; simp
  rw [hv_last, hh_last]
  have he1 : (exitPort (Fin.last k) r).1 = r := rfl
  rw [he1, hvr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hport : exitPort (Fin.last k) r = (r, ((Fin.last (k + 1)).val + r.val) % 2 == 0) := by
    simp only [exitPort, Fin.val_last, Prod.mk.injEq, true_and]
    cases hmod : (k + r.val) % 2 with
    | zero =>
      have : (k + 1 + r.val) % 2 = 1 := by omega
      simp [this]
    | succ m =>
      have : m = 0 := by omega
      subst this
      have : (k + 1 + r.val) % 2 = 0 := by omega
      simp [this]
  rw [hport, colPerm_entry_eq_exit (Fin.last (k + 1)) hm r]
  rfl

lemma nextStrand_snoc_entry_new_true {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) {r : Fin n}
    (hvw : vm (piWest (k + 1) hm r) = true) :
    nextStrand (Fin.snoc v vm) (Fin.snoc h hm) (entryOf (k + 1) r) =
      exitEmb (k + 1) (piEast (k + 1) hm (piWest (k + 1) hm r)) := by
  simp only [nextStrand, Equiv.coe_fn_mk, nextStrandFun, entryOf, goesEast_entryPort,
    Bool.false_eq_true, ↓reduceIte, westMate]
  have hh_last : Fin.snoc (α := fun _ => HMask n) h hm (Fin.last (k + 1)) = hm := by simp
  rw [hh_last, colPerm_symm_entry_eq (Fin.last (k + 1)) hm r]
  simp only [Fin.val_last, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
  have hv_last : Fin.snoc (α := fun _ => VMask n) v vm ⟨k, Nat.lt_succ_self k⟩ = vm := by
    change Fin.snoc (α := fun _ => VMask n) v vm (Fin.last k) = vm; simp
  rw [hv_last, hvw]
  simp only [↓reduceIte, exitEmb_apply]
  have hflip : (!((k + 1 + (piWest (k + 1) hm r).val) % 2 == 1)) =
      (((Fin.last (k + 1)).val + (piWest (k + 1) hm r).val) % 2 == 0) := by
    simp only [Fin.val_last]
    cases hmod : (k + 1 + (piWest (k + 1) hm r).val) % 2 with
    | zero => rfl
    | succ m =>
      have : m = 0 := by omega
      subst this; rfl
  rw [hflip, colPerm_entry_eq_exit (Fin.last (k + 1)) hm (piWest (k + 1) hm r)]
  rfl

lemma nextStrand_snoc_entry_new_false {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) {r : Fin n}
    (hvw : vm (piWest (k + 1) hm r) = false) :
    nextStrand (Fin.snoc v vm) (Fin.snoc h hm) (entryOf (k + 1) r) =
      emb (nextStrand v h (exitEmb k (piWest (k + 1) hm r))) := by
  rw [nextStrand_exitEmb_eq_entryOf]
  simp only [nextStrand, Equiv.coe_fn_mk, nextStrandFun, entryOf, goesEast_entryPort,
    Bool.false_eq_true, ↓reduceIte, westMate]
  have hh_last : Fin.snoc (α := fun _ => HMask n) h hm (Fin.last (k + 1)) = hm := by simp
  rw [hh_last, colPerm_symm_entry_eq (Fin.last (k + 1)) hm r]
  simp only [Fin.val_last, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
  have hv_last : Fin.snoc (α := fun _ => VMask n) v vm ⟨k, Nat.lt_succ_self k⟩ = vm := by
    change Fin.snoc (α := fun _ => VMask n) v vm (Fin.last k) = vm; simp
  rw [hv_last, hvw]
  simp only [Bool.false_eq_true, ↓reduceIte, emb_apply, entryPort,
    Fin.val_last, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, true_and]
  cases hmod : (k + (piWest (k + 1) hm r).val) % 2 with
  | zero =>
    have : (k + 1 + (piWest (k + 1) hm r).val) % 2 = 1 := by omega
    simp [this]
  | succ m =>
    have : m = 0 := by omega
    subst this
    have : (k + 1 + (piWest (k + 1) hm r).val) % 2 = 0 := by omega
    simp [this]

lemma snoc_step_stay_in_emb {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) (x y : Strand n k)
    (hstep : nextStrand (Fin.snoc v vm) (Fin.snoc h hm) (emb x) = emb y) :
    y = nextStrand v h x := by
  by_cases hx : ∃ r, x = exitEmb k r
  · rcases hx with ⟨r, rfl⟩
    cases hvr : vm r
    · rw [nextStrand_snoc_exit_old_false v h vm hm hvr] at hstep
      exact False.elim ((emb_ne_exitEmb y _).symm hstep)
    · rw [nextStrand_snoc_exit_old_true v h vm hm hvr] at hstep
      exact (emb.injective hstep).symm
  · push Not at hx
    rw [nextStrand_snoc_interior v h vm hm x hx] at hstep
    exact (emb.injective hstep).symm

lemma snoc_entry_into_emb {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) (z : Strand n (k + 1)) (y : Strand n k)
    (hz : ∀ x : Strand n k, z ≠ emb x)
    (hstep : nextStrand (Fin.snoc v vm) (Fin.snoc h hm) z = emb y) :
    ∃ w : Fin n, vm w = false ∧ y = nextStrand v h (exitEmb k w) := by
  rcases strand_succ_cases z with ⟨x, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact False.elim (hz x rfl)
  · rw [nextStrand_exitEmb_eq_entryOf] at hstep
    exact False.elim ((emb_ne_entryOf y r).symm hstep)
  · cases hvw : vm (piWest (k + 1) hm r)
    · rw [nextStrand_snoc_entry_new_false v h vm hm hvw] at hstep
      exact ⟨piWest (k + 1) hm r, hvw, (emb.injective hstep).symm⟩
    · rw [nextStrand_snoc_entry_new_true v h vm hm hvw] at hstep
      exact False.elim ((emb_ne_exitEmb y _).symm hstep)

lemma snoc_reach_emb_decomp {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) (r : Fin n) (M : ℕ) (x : Strand n k)
    (hM : (nextStrand (Fin.snoc v vm) (Fin.snoc h hm))^[M] (exitEmb (k + 1) r) = emb x) :
    ∃ (w : Fin n) (L : ℕ), vm w = false ∧ 1 ≤ L ∧ (nextStrand v h)^[L] (exitEmb k w) = x := by
  set F' := nextStrand (Fin.snoc v vm) (Fin.snoc h hm)
  set F := nextStrand v h
  induction M generalizing x with
  | zero =>
    exact False.elim (emb_ne_exitEmb x r hM.symm)
  | succ M' ih =>
    rw [Function.iterate_succ_apply'] at hM
    set z := F'^[M'] (exitEmb (k + 1) r)
    by_cases hz : ∃ x0 : Strand n k, z = emb x0
    · rcases hz with ⟨x0, hx0⟩
      rw [hx0] at hM
      have hxeq : x = F x0 := snoc_step_stay_in_emb v h vm hm x0 x hM
      rcases ih x0 hx0 with ⟨w, L, hvw, hL, hFL⟩
      refine ⟨w, L + 1, hvw, by omega, ?_⟩
      rw [Function.iterate_succ_apply', hFL, hxeq]
    · push Not at hz
      rcases snoc_entry_into_emb v h vm hm z x hz hM with ⟨w, hvw, hxeq⟩
      exact ⟨w, 1, hvw, le_refl 1, hxeq.symm⟩

lemma allReach_of_allReach_snoc {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n)
    (hall : AllReach (nextStrand (Fin.snoc v vm) (Fin.snoc h hm)) (exitEmb (k + 1))) :
    AllReach (nextStrand v h) (exitEmb k) := by
  intro x
  rcases hall (emb x) with ⟨r, M, hM⟩
  rcases snoc_reach_emb_decomp v h vm hm r M x hM with ⟨w, L, _, _, hFL⟩
  exact ⟨w, L, hFL⟩

lemma firstReturn_descent {α : Type*} {n : ℕ} {f : Equiv.Perm α} {ι : Fin n ↪ α}
    {σ : Equiv.Perm (Fin n)} (hfr : FirstReturn f ι σ) :
    ∀ (M : ℕ) (a b : Fin n), f^[M] (ι a) = ι b → ∃ t : ℕ, σ^[t] a = b := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a b hab
    cases M with
    | zero => exact ⟨0, ι.injective hab⟩
    | succ M' =>
      rcases hfr a with ⟨m, hm_eq, hm_min⟩
      have hle : m + 1 ≤ M' + 1 := by
        by_contra hlt
        push Not at hlt
        exact hm_min (M' + 1) (Nat.succ_pos _) (by omega) b hab
      have hlt2 : M' + 1 - (m + 1) < M' + 1 := by omega
      have hstep : f^[M' + 1 - (m + 1)] (ι (σ a)) = ι b := by
        rw [← hm_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hab]
      rcases ih _ hlt2 (σ a) b hstep with ⟨t, ht⟩
      exact ⟨t + 1, by rw [Function.iterate_succ_apply, ht]⟩

lemma snoc_segment_follow {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) {u : Fin n} {m : ℕ}
    (hm_min : ∀ j, 1 ≤ j → j ≤ m → ∀ r', (nextStrand v h)^[j] (exitEmb k u) ≠ exitEmb k r') :
    ∀ j, j ≤ m →
      (nextStrand (Fin.snoc v vm) (Fin.snoc h hm))^[j] (emb (nextStrand v h (exitEmb k u))) =
        emb ((nextStrand v h)^[j + 1] (exitEmb k u)) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [nextStrand_snoc_interior v h vm hm _ (hm_min (j + 1) (Nat.succ_pos _) (by omega))]
    rw [← Function.iterate_succ_apply' (f := nextStrand v h) (n := j + 1)]

lemma snoc_chain_follow {n k : ℕ} (v : Fin k → VMask n) (h : Fin (k + 1) → HMask n)
    (vm : VMask n) (hm : HMask n) {σ : Equiv.Perm (Fin n)}
    (hfr : FirstReturn (nextStrand v h) (exitEmb k) σ) :
    ∀ (t : ℕ) (u : Fin n),
      (∀ j, 1 ≤ j → j ≤ t → vm (σ^[j] u) = true) →
      ∃ M : ℕ,
        (nextStrand (Fin.snoc v vm) (Fin.snoc h hm))^[M] (emb (nextStrand v h (exitEmb k u))) =
          emb (exitEmb k (σ^[t + 1] u)) ∧
        ∀ s, s ≤ M → ∃ z : Strand n k,
          (nextStrand (Fin.snoc v vm) (Fin.snoc h hm))^[s] (emb (nextStrand v h (exitEmb k u))) =
            emb z := by
  intro t
  induction t with
  | zero =>
    intro u _
    rcases hfr u with ⟨m, hm_eq, hm_min⟩
    refine ⟨m, ?_, fun s hs => ?_⟩
    · rw [snoc_segment_follow v h vm hm hm_min m (le_refl m), hm_eq]; rfl
    · exact ⟨(nextStrand v h)^[s + 1] (exitEmb k u), snoc_segment_follow v h vm hm hm_min s hs⟩
  | succ t ih =>
    intro u hall
    rcases hfr u with ⟨m, hm_eq, hm_min⟩
    have hvm1 : vm (σ u) = true := hall 1 (le_refl 1) (by omega)
    have hall' : ∀ j, 1 ≤ j → j ≤ t → vm (σ^[j] (σ u)) = true := by
      intro j hj1 hj2
      rw [← Function.iterate_succ_apply]
      exact hall (j + 1) (by omega) (by omega)
    rcases ih (σ u) hall' with ⟨M2, hM2, hstay2⟩
    refine ⟨M2 + (m + 1), ?_, fun s hs => ?_⟩
    · rw [Function.iterate_add_apply, Function.iterate_succ_apply',
        snoc_segment_follow v h vm hm hm_min m (le_refl m), hm_eq,
        nextStrand_snoc_exit_old_true v h vm hm hvm1, hM2]
      rw [← Function.iterate_succ_apply]
    · by_cases hsm : s ≤ m
      · exact ⟨(nextStrand v h)^[s + 1] (exitEmb k u), snoc_segment_follow v h vm hm hm_min s hsm⟩
      · have hs1 : m + 1 ≤ s := by omega
        have hstep1 : (nextStrand (Fin.snoc v vm) (Fin.snoc h hm))^[m + 1]
            (emb (nextStrand v h (exitEmb k u))) = emb (nextStrand v h (exitEmb k (σ u))) := by
          rw [Function.iterate_succ_apply', snoc_segment_follow v h vm hm hm_min m (le_refl m),
            hm_eq, nextStrand_snoc_exit_old_true v h vm hm hvm1]
        have hsplit : s = (s - (m + 1)) + (m + 1) := by omega
        rw [hsplit, Function.iterate_add_apply, hstep1]
        exact hstay2 (s - (m + 1)) (by omega)

lemma allReach_reduce_to_segment {α : Type*} {n : ℕ} {f : Equiv.Perm α} {ι : Fin n ↪ α}
    {σ : Equiv.Perm (Fin n)} (hall : AllReach f ι) (hfr : FirstReturn f ι σ) (x : α) :
    ∃ (u : Fin n) (s m : ℕ),
      f^[m + 1] (ι u) = ι (σ u) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ r', f^[j] (ι u) ≠ ι r') ∧
      1 ≤ s ∧ s ≤ m + 1 ∧ f^[s] (ι u) = x := by
  rcases hall x with ⟨u0, M, hM⟩
  suffices ∀ M (u : Fin n), f^[M] (ι u) = x →
      ∃ (u' : Fin n) (s m : ℕ),
        f^[m + 1] (ι u') = ι (σ u') ∧
        (∀ j, 1 ≤ j → j ≤ m → ∀ r', f^[j] (ι u') ≠ ι r') ∧
        1 ≤ s ∧ s ≤ m + 1 ∧ f^[s] (ι u') = x by
    exact this M u0 hM
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro u hMu
    cases M with
    | zero =>
      rcases hfr (σ⁻¹ u) with ⟨m, hm_eq, hm_min⟩
      have hinv : σ (σ⁻¹ u) = u := Equiv.apply_symm_apply σ u
      rw [hinv] at hm_eq
      exact ⟨σ⁻¹ u, m + 1, m, by rw [hinv]; exact hm_eq, hm_min,
        Nat.succ_pos _, le_refl _, by rw [hm_eq]; exact hMu⟩
    | succ M' =>
      rcases hfr u with ⟨m, hm_eq, hm_min⟩
      by_cases hle : M' + 1 ≤ m + 1
      · exact ⟨u, M' + 1, m, hm_eq, hm_min, Nat.succ_pos _, hle, hMu⟩
      · have hlt : M' + 1 - (m + 1) < M' + 1 := by omega
        have hstep : f^[M' + 1 - (m + 1)] (ι (σ u)) = x := by
          rw [← hm_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hMu]
        exact ih _ hlt (σ u) hstep

def rawState {n : ℕ} : (k : ℕ) → Config n k → Option (Equiv.Perm (Fin n))
  | 0, (_, h) => some (piOdd (h 0) * piEven (h 0))
  | k + 1, (v', h') =>
    (rawState k (Fin.init v', Fin.init h')).bind fun σ =>
      (cutStep σ (v' (Fin.last k))).map fun cs =>
        piEast (k + 1) (h' (Fin.last (k + 1))) * cs * piWest (k + 1) (h' (Fin.last (k + 1)))

theorem rawState_spec {n : ℕ} : ∀ (k : ℕ) (cfg : Config n k),
    (∀ σ, rawState k cfg = some σ →
      AllReach (nextStrand cfg.1 cfg.2) (exitEmb k) ∧
      FirstReturn (nextStrand cfg.1 cfg.2) (exitEmb k) σ) ∧
    (rawState k cfg = none → ¬ AllReach (nextStrand cfg.1 cfg.2) (exitEmb k))
  | 0, (v, h) => by
    constructor
    · intro σ hσ
      simp only [rawState, Option.some.injEq] at hσ
      subst hσ
      constructor
      · intro x
        rcases x with ⟨c, e⟩
        have hc0 : c = Fin.last 0 := by ext; simp
        subst hc0
        rcases port_eq_exit_or_entry (Fin.last 0) e with he | he
        · refine ⟨e.1, 0, ?_⟩
          simp only [Function.iterate_zero_apply, exitEmb_apply, Prod.mk.injEq, true_and]
          exact he.symm
        · refine ⟨e.1, 1, ?_⟩
          rw [Function.iterate_one, nextStrand_exitEmb_eq_entryOf]
          simp only [entryOf, Prod.mk.injEq, true_and]
          exact he.symm
      · intro r
        refine ⟨1, ?_, fun j hj1 hj2 r' => ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_one, nextStrand_exitEmb_eq_entryOf]
          simp only [nextStrand, Equiv.coe_fn_mk, nextStrandFun, entryOf, goesEast_entryPort,
            Bool.false_eq_true, ↓reduceIte, westMate, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          rw [colPerm_symm_entry_eq (Fin.last 0) (h (Fin.last 0)) r]
          have hflip : (!(((Fin.last 0).val + (piWest (Fin.last 0).val (h (Fin.last 0)) r).val) % 2 == 1)) =
              (((Fin.last 0).val + (piWest (Fin.last 0).val (h (Fin.last 0)) r).val) % 2 == 0) := by
            cases hmod : ((Fin.last 0).val + (piWest (Fin.last 0).val (h (Fin.last 0)) r).val) % 2 with
            | zero => rfl
            | succ m =>
              have : m = 0 := by omega
              subst this; rfl
          dsimp only
          rw [hflip, colPerm_entry_eq_exit (Fin.last 0) (h (Fin.last 0)) (piWest (Fin.last 0).val (h (Fin.last 0)) r)]
          have h0 : Fin.last 0 = (0 : Fin 1) := rfl
          simp [exitEmb_apply, piEast, piWest, h0, Equiv.Perm.mul_apply]
        · have hj : j = 1 := by omega
          subst hj
          rw [Function.iterate_one, nextStrand_exitEmb_eq_entryOf]
          simp only [entryOf, exitEmb_apply, ne_eq, Prod.mk.injEq, true_and]
          exact (exitPort_ne_entryPort (Fin.last 0) r' r).symm
    · intro hnone; simp [rawState] at hnone
  | k + 1, (v', h') => by
    set v := Fin.init v'
    set h := Fin.init h'
    set vm := v' (Fin.last k)
    set hm := h' (Fin.last (k + 1))
    have hv' : Fin.snoc v vm = v' := Fin.snoc_init_self v'
    have hh' : Fin.snoc h hm = h' := Fin.snoc_init_self h'
    rw [← hv', ← hh']
    have hraw : rawState (k + 1) (Fin.snoc v vm, Fin.snoc h hm) =
        (rawState k (v, h)).bind fun σ =>
          (cutStep σ vm).map fun cs => piEast (k + 1) hm * cs * piWest (k + 1) hm := by
      simp only [rawState, Fin.init_snoc, Fin.snoc_last]
    rcases rawState_spec k (v, h) with ⟨ih_some, ih_none⟩
    set F := nextStrand v h
    set F' := nextStrand (Fin.snoc v vm) (Fin.snoc h hm)
    cases hprev : rawState k (v, h) with
    | none =>
      rw [hraw, hprev]
      simp only [Option.bind_none]
      refine ⟨fun _ h => by simp at h, fun _ hall => ih_none hprev (allReach_of_allReach_snoc v h vm hm hall)⟩
    | some σ =>
      rcases ih_some σ hprev with ⟨hreach, hfr⟩
      rw [hraw, hprev]
      simp only [Option.bind_some]
      by_cases hno : noAllTrueCycle σ vm = true
      · have hcut : ∃ cs, cutStep σ vm = some cs ∧ ∀ r, cs r = cutFun σ vm r := by
          simp only [cutStep, hno, ↓reduceDIte]
          exact ⟨_, rfl, fun _ => rfl⟩
        rcases hcut with ⟨cs, hcs_eq, hcs_apply⟩
        rw [hcs_eq]
        simp only [Option.map_some]
        refine ⟨fun σ' hσ' => ?_, fun h => by simp at h⟩
        simp only [Option.some.injEq] at hσ'
        subst hσ'
        constructor
        · -- AllReach F' (exitEmb (k + 1))
          intro y
          rcases strand_succ_cases y with ⟨x, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rcases allReach_reduce_to_segment hreach hfr x with
              ⟨u, s, m, hm_eq, hm_min, hs1, hs2, hfs⟩
            have hno_inv : noAllTrueCycle σ⁻¹ vm = true := by rwa [noAllTrueCycle_inv]
            have hex_inv := (noAllTrueCycle_iff σ⁻¹ vm).mp hno_inv u
            have his_inv := (exists_false_iff_isSome σ⁻¹ vm u).mp hex_inv
            rcases Option.isSome_iff_exists.mp his_inv with ⟨w, hw_some⟩
            rcases (firstFalseAux_eq_some_iff σ⁻¹ vm n u w).mp hw_some with
              ⟨t, _, hst_inv, hvw, hall_inv⟩
            have hst : σ^[t] w = u := (perm_inv_iterate_eq_iff σ t u w).mp hst_inv
            let r := (piWest (k + 1) hm).symm w
            have hrw : piWest (k + 1) hm r = w := Equiv.apply_symm_apply _ _
            have hstep2 : F'^[2] (exitEmb (k + 1) r) = emb (F (exitEmb k w)) := by
              rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
                nextStrand_exitEmb_eq_entryOf, nextStrand_snoc_entry_new_false v h vm hm (by rwa [hrw]),
                hrw]
            cases t with
            | zero =>
              simp only [Function.iterate_zero_apply] at hst
              subst hst
              refine ⟨r, (s - 1) + 2, ?_⟩
              rw [Function.iterate_add_apply, hstep2,
                snoc_segment_follow v h vm hm hm_min (s - 1) (by omega),
                Nat.sub_add_cancel hs1, hfs]
            | succ t' =>
              have hall_fwd : ∀ j, 1 ≤ j → j ≤ t' → vm (σ^[j] w) = true := by
                intro j hj1 hj2
                have hback : σ^[j] w = ((σ⁻¹ : Equiv.Perm (Fin n)))^[t' + 1 - j] u := by
                  rw [eq_comm, perm_inv_iterate_eq_iff, ← Function.iterate_add_apply,
                    show t' + 1 - j + j = t' + 1 by omega]
                  exact hst
                rw [hback]
                exact hall_inv (t' + 1 - j) (by omega)
              have hvu : vm u = true := hall_inv 0 (Nat.succ_pos _)
              rcases snoc_chain_follow v h vm hm hfr t' w hall_fwd with ⟨M, hM, _⟩
              rw [hst] at hM
              refine ⟨r, (s - 1) + (1 + (M + 2)), ?_⟩
              rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
                hstep2, hM, Function.iterate_one,
                nextStrand_snoc_exit_old_true v h vm hm hvu,
                snoc_segment_follow v h vm hm hm_min (s - 1) (by omega),
                Nat.sub_add_cancel hs1, hfs]
          · exact ⟨r, 0, rfl⟩
          · exact ⟨r, 1, by rw [Function.iterate_one]; exact nextStrand_exitEmb_eq_entryOf _ _ r⟩
        · -- FirstReturn F' (exitEmb (k + 1)) (piEast * cs * piWest)
          intro r
          set w := piWest (k + 1) hm r
          cases hvw : vm w
          · rcases cutFun_spec hno hvw with ⟨t, _, hst, hvu, hall_vm⟩
            have hstep2 : F'^[2] (exitEmb (k + 1) r) = emb (F (exitEmb k w)) := by
              rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
                nextStrand_exitEmb_eq_entryOf, nextStrand_snoc_entry_new_false v h vm hm hvw]
            rcases snoc_chain_follow v h vm hm hfr t w hall_vm with ⟨M, hM, hstay⟩
            refine ⟨M + 2, ?_, fun j hj1 hj2 r' => ?_⟩
            · rw [show M + 2 + 1 = 1 + (M + 2) by omega, Function.iterate_add_apply,
                Function.iterate_add_apply, hstep2, hM, hst, Function.iterate_one,
                nextStrand_snoc_exit_old_false v h vm hm hvu]
              simp [Equiv.Perm.mul_apply, hcs_apply, w]
            · by_cases hj_one : j = 1
              · subst hj_one
                rw [Function.iterate_one, nextStrand_exitEmb_eq_entryOf]
                simp only [entryOf, exitEmb_apply, ne_eq, Prod.mk.injEq, true_and]
                exact (exitPort_ne_entryPort (Fin.last (k + 1)) r' r).symm
              · have hge2 : 2 ≤ j := by omega
                have hsplit : j = (j - 2) + 2 := by omega
                rw [hsplit, Function.iterate_add_apply, hstep2]
                rcases hstay (j - 2) (by omega) with ⟨z, hz⟩
                rw [hz]
                exact emb_ne_exitEmb z r'
          · refine ⟨1, ?_, fun j hj1 hj2 r' => ?_⟩
            · rw [show (1 + 1 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
                Function.iterate_one, nextStrand_exitEmb_eq_entryOf,
                nextStrand_snoc_entry_new_true v h vm hm hvw]
              simp [Equiv.Perm.mul_apply, hcs_apply, cutFun, hvw, w]
            · have hj : j = 1 := by omega
              subst hj
              rw [Function.iterate_one, nextStrand_exitEmb_eq_entryOf]
              simp only [entryOf, exitEmb_apply, ne_eq, Prod.mk.injEq, true_and]
              exact (exitPort_ne_entryPort (Fin.last (k + 1)) r' r).symm
      · have hcut : cutStep σ vm = none := by simp [cutStep, hno]
        rw [hcut]
        simp only [Option.map_none]
        refine ⟨fun _ h => by simp at h, fun _ hall => ?_⟩
        have hnot_all : ¬ ∀ x : Fin n, ∃ t : ℕ, vm (σ^[t] x) = false := by
          intro h1; exact hno ((noAllTrueCycle_iff σ vm).mpr h1)
        push Not at hnot_all
        rcases hnot_all with ⟨u0, hu0⟩
        rcases hall (emb (exitEmb k u0)) with ⟨r, M, hM⟩
        rcases snoc_reach_emb_decomp v h vm hm r M (exitEmb k u0) hM with ⟨w, L, hvw, _, hFL⟩
        rcases firstReturn_descent hfr L w u0 hFL with ⟨t, ht⟩
        rcases perm_reach_symm σ ⟨t, ht⟩ with ⟨t', ht'⟩
        have htrue : vm (σ^[t'] u0) ≠ false := hu0 t'
        rw [ht'] at htrue
        exact htrue hvw

/-! ### Section 5: Time-homogeneous automaton, counting bijection, and dual operator -/

def initState {n : ℕ} (hm : HMask n) : Equiv.Perm (Fin n) :=
  piOdd hm * piEven hm

def stepState {n : ℕ} (τ : Equiv.Perm (Fin n)) (vm : VMask n) (hm : HMask n) :
    Option (Equiv.Perm (Fin n)) :=
  (cutStep τ⁻¹ vm).map fun cs => piOdd hm * cs * piEven hm

def homState {n : ℕ} : (k : ℕ) → Config n k → Option (Equiv.Perm (Fin n))
  | 0, (_, h) => some (initState (h 0))
  | k + 1, (v', h') =>
    (homState k (Fin.init v', Fin.init h')).bind fun τ =>
      stepState τ (v' (Fin.last k)) (h' (Fin.last (k + 1)))

lemma homState_eq_rawState {n : ℕ} : ∀ (k : ℕ) (cfg : Config n k),
    homState k cfg = (rawState k cfg).map (if k % 2 = 0 then id else Inv.inv)
  | 0, (_, h) => rfl
  | k + 1, (v', h') => by
    simp only [homState, rawState, homState_eq_rawState k (Fin.init v', Fin.init h')]
    cases hraw : rawState k (Fin.init v', Fin.init h') with
    | none => simp
    | some σ =>
      simp only [Option.map_some, Option.bind_some, stepState]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk, ↓reduceIte, id_eq, hk1, piEast, piWest, cutStep_inv, Option.map_map]
        cases hcs : cutStep σ (v' (Fin.last k)) with
        | none => simp
        | some cs =>
          simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
          simp only [mul_inv_rev, piEven_inv, piOdd_inv, mul_assoc]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, ↓reduceIte, hk1, inv_inv, piEast, piWest, Option.map_map]
        cases hcs : cutStep σ (v' (Fin.last k)) with
        | none => simp
        | some cs =>
          simp only [Option.map_some, Function.comp_apply, id_eq]

lemma singleLoop_iff_homState {n k : ℕ} (hn : 0 < n) (cfg : Config n k) :
    singleLoop (toPlacement cfg) ↔ ∃ τ, homState k cfg = some τ ∧ IsSingleCycle τ := by
  rw [singleLoop_iff_isSingleCycle cfg.1 cfg.2, homState_eq_rawState]
  rcases rawState_spec k cfg with ⟨hsome, hnone⟩
  cases hraw : rawState k cfg with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_and, exists_false, iff_false]
    intro hcyc
    have hreach : AllReach (nextStrand cfg.1 cfg.2) (exitEmb k) := by
      intro x
      rcases hcyc.2 (exitEmb k ⟨0, hn⟩) x with ⟨m, hm⟩
      exact ⟨⟨0, hn⟩, m, hm⟩
    exact hnone hraw hreach
  | some σ =>
    rcases hsome σ hraw with ⟨hreach, hfr⟩
    rw [isSingleCycle_iff_firstReturn hn hfr]
    simp only [hreach, true_and, Option.map_some, Option.some.injEq, exists_eq_left']
    by_cases hk : k % 2 = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, isSingleCycle_inv_iff]

def countVec (n : ℕ) : ℕ → (Equiv.Perm (Fin n) → ℕ)
  | 0, τ => ∑ hm : HMask n, if initState hm = τ then 1 else 0
  | k + 1, τ' =>
    ∑ τ : Equiv.Perm (Fin n), countVec n k τ *
      ∑ vm : VMask n, ∑ hm : HMask n, if stepState τ vm hm = some τ' then 1 else 0

lemma card_homState_eq_countVec (n : ℕ) : ∀ (k : ℕ) (τ : Equiv.Perm (Fin n)),
    Fintype.card { cfg : Config n k // homState k cfg = some τ } = countVec n k τ
  | 0, τ => by
    classical
    let e : { cfg : Config n 0 // homState 0 cfg = some τ } ≃ { hm : HMask n // initState hm = τ } :=
      { toFun := fun ⟨cfg, hcfg⟩ => ⟨cfg.2 0, by simpa [homState] using hcfg⟩
        invFun := fun ⟨hm, hhm⟩ => ⟨(Fin.elim0, fun _ => hm), by simpa [homState] using hhm⟩
        left_inv := fun ⟨⟨v, h⟩, _⟩ => by
          apply Subtype.ext
          ext c r
          · exact Fin.elim0 c
          · have : c = 0 := by ext; simp
            subst this; rfl
        right_inv := fun ⟨hm, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]
    rfl
  | k + 1, τ' => by
    classical
    let splitEquiv : Config n (k + 1) ≃ Config n k × VMask n × HMask n :=
      { toFun := fun ⟨v', h'⟩ => ((Fin.init v', Fin.init h'), v' (Fin.last k), h' (Fin.last (k + 1)))
        invFun := fun ⟨⟨v, h⟩, vm, hm⟩ => (Fin.snoc v vm, Fin.snoc h hm)
        left_inv := fun ⟨v', h'⟩ => Prod.ext (Fin.snoc_init_self v') (Fin.snoc_init_self h')
        right_inv := fun ⟨⟨v, h⟩, vm, hm⟩ => by
          simp only [Fin.init_snoc, Fin.snoc_last] }
    have hhom_split : ∀ cfg : Config n (k + 1),
        homState (k + 1) cfg =
          (homState k (splitEquiv cfg).1).bind fun τ =>
            stepState τ (splitEquiv cfg).2.1 (splitEquiv cfg).2.2 := by
      rintro ⟨v', h'⟩; rfl
    let e1 : { cfg : Config n (k + 1) // homState (k + 1) cfg = some τ' } ≃
        Σ τ : Equiv.Perm (Fin n),
          { cfg : Config n k // homState k cfg = some τ } ×
          { p : VMask n × HMask n // stepState τ p.1 p.2 = some τ' } :=
      { toFun := fun ⟨cfg, hcfg⟩ =>
          match h0 : homState k (splitEquiv cfg).1 with
          | none => absurd (by rw [hhom_split, h0] at hcfg; exact hcfg) (by simp)
          | some τ =>
            ⟨τ, ⟨(splitEquiv cfg).1, h0⟩, ⟨(splitEquiv cfg).2, by
              rw [hhom_split, h0] at hcfg; exact hcfg⟩⟩
        invFun := fun ⟨τ, ⟨cfg0, h0⟩, ⟨⟨vm, hm⟩, hstep⟩⟩ =>
          ⟨splitEquiv.symm (cfg0, vm, hm), by
            rw [hhom_split, Equiv.apply_symm_apply, h0]; exact hstep⟩
        left_inv := fun ⟨cfg, hcfg⟩ => by
          apply Subtype.ext
          dsimp only
          split
          · next h0 => exfalso; rw [hhom_split, h0] at hcfg; simp at hcfg
          · next τ h0 => exact splitEquiv.left_inv cfg
        right_inv := fun ⟨τ, ⟨cfg0, h0⟩, ⟨⟨vm, hm⟩, hstep⟩⟩ => by
          dsimp only
          split
          · next hnone => rw [Equiv.apply_symm_apply, h0] at hnone; cases hnone
          · next τ0 hsome =>
            rw [Equiv.apply_symm_apply, h0] at hsome
            cases hsome
            simp only [Equiv.apply_symm_apply] }
    rw [Fintype.card_congr e1, Fintype.card_sigma]
    simp only [Fintype.card_prod, card_homState_eq_countVec n k, countVec]
    congr 1
    ext τ
    congr 1
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]

def dot {n : ℕ} (c w : Equiv.Perm (Fin n) → ℕ) : ℕ :=
  ∑ τ : Equiv.Perm (Fin n), c τ * w τ

def w0 (n : ℕ) (hn : 0 < n) (τ : Equiv.Perm (Fin n)) : ℕ :=
  if isSingleCycleBool hn τ then 1 else 0

lemma T_eq_dot {n : ℕ} (hn : 0 < n) (k : ℕ) :
    T n (k + 1) = dot (countVec n k) (w0 n hn) := by
  classical
  rw [T, Nat.card_eq_fintype_card]
  have e1 : { p : Placement n (k + 1) // singleLoop p } ≃
      { cfg : Config n k // ∃ τ, homState k cfg = some τ ∧ IsSingleCycle τ } :=
    Equiv.subtypeEquiv (placementEquiv n k) fun p => by
      have hp : toPlacement (placementEquiv n k p) = p := (placementEquiv n k).left_inv p
      rw [← singleLoop_iff_homState hn, hp]
  have e2 : { cfg : Config n k // ∃ τ, homState k cfg = some τ ∧ IsSingleCycle τ } ≃
      Σ τ : Equiv.Perm (Fin n),
        { cfg : Config n k // homState k cfg = some τ } × PLift (IsSingleCycle τ) :=
    { toFun := fun ⟨cfg, hcfg⟩ =>
        match h0 : homState k cfg with
        | none => absurd (by rcases hcfg with ⟨τ, h1, _⟩; rw [h0] at h1; cases h1) id
        | some τ =>
          ⟨τ, ⟨cfg, h0⟩, ⟨by rcases hcfg with ⟨τ', h1, h2⟩; rw [h0] at h1; cases h1; exact h2⟩⟩
      invFun := fun ⟨τ, ⟨cfg, h0⟩, ⟨hcyc⟩⟩ => ⟨cfg, ⟨τ, h0, hcyc⟩⟩
      left_inv := fun ⟨cfg, hcfg⟩ => by
        apply Subtype.ext
        dsimp only
        split
        · next h0 => exfalso; rcases hcfg with ⟨τ, h1, _⟩; rw [h0] at h1; cases h1
        · rfl
      right_inv := fun ⟨τ, ⟨cfg, h0⟩, ⟨hcyc⟩⟩ => by
        dsimp only
        split
        · next h1 => rw [h0] at h1; cases h1
        · next τ' h1 => rw [h0] at h1; cases h1; rfl }
  rw [Fintype.card_congr e1, Fintype.card_congr e2, Fintype.card_sigma]
  simp only [Fintype.card_prod, card_homState_eq_countVec, dot, w0]
  congr 1
  ext τ
  congr 1
  by_cases hcyc : IsSingleCycle τ
  · have hb : isSingleCycleBool hn τ = true := (isSingleCycleBool_eq_true_iff hn τ).mpr hcyc
    simp only [hb, ↓reduceIte]
    have : Unique (PLift (IsSingleCycle τ)) := ⟨⟨⟨hcyc⟩⟩, fun ⟨_⟩ => rfl⟩
    exact Fintype.card_unique
  · have hb : isSingleCycleBool hn τ = false := by
      cases h : isSingleCycleBool hn τ
      · rfl
      · exact False.elim (hcyc ((isSingleCycleBool_eq_true_iff hn τ).mp h))
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have : IsEmpty (PLift (IsSingleCycle τ)) := ⟨fun ⟨h⟩ => hcyc h⟩
    exact Fintype.card_eq_zero

def hDual {n : ℕ} (w : Equiv.Perm (Fin n) → ℕ) (cs : Equiv.Perm (Fin n)) : ℕ :=
  ∑ hm : HMask n, w (piOdd hm * cs * piEven hm)

def vDual {n : ℕ} (g : Equiv.Perm (Fin n) → ℕ) (τ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ vm : VMask n, match cutStep τ⁻¹ vm with
    | none => 0
    | some cs => g cs

def stepDual {n : ℕ} (w : Equiv.Perm (Fin n) → ℕ) (τ : Equiv.Perm (Fin n)) : ℕ :=
  vDual (hDual w) τ

lemma dot_countVec_succ {n : ℕ} (k : ℕ) (w : Equiv.Perm (Fin n) → ℕ) :
    dot (countVec n (k + 1)) w = dot (countVec n k) (stepDual w) := by
  classical
  simp only [dot, countVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext τ
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [stepDual, vDual, hDual]
  congr 1
  ext vm
  rw [Finset.sum_comm]
  cases hcs : cutStep τ⁻¹ vm with
  | none =>
    simp [stepState, hcs]
  | some cs =>
    congr 1
    ext hm
    simp [stepState, hcs]

lemma dot_countVec_zero {n : ℕ} (w : Equiv.Perm (Fin n) → ℕ) :
    dot (countVec n 0) w = ∑ hm : HMask n, w (initState hm) := by
  classical
  simp only [dot, countVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext hm
  simp

lemma dot_add {n : ℕ} (c w1 w2 : Equiv.Perm (Fin n) → ℕ) :
    dot c (fun τ => w1 τ + w2 τ) = dot c w1 + dot c w2 := by
  simp only [dot, mul_add, Finset.sum_add_distrib]

lemma dot_const_mul {n : ℕ} (c w : Equiv.Perm (Fin n) → ℕ) (a : ℕ) :
    dot c (fun τ => a * w τ) = a * dot c w := by
  simp only [dot, Finset.mul_sum]
  congr 1; ext τ; ring

lemma vDual_add {n : ℕ} (g1 g2 : Equiv.Perm (Fin n) → ℕ) (τ : Equiv.Perm (Fin n)) :
    vDual (fun cs => g1 cs + g2 cs) τ = vDual g1 τ + vDual g2 τ := by
  simp only [vDual, ← Finset.sum_add_distrib]
  congr 1; ext vm
  cases cutStep τ⁻¹ vm <;> simp

lemma vDual_const_mul {n : ℕ} (g : Equiv.Perm (Fin n) → ℕ) (a : ℕ) (τ : Equiv.Perm (Fin n)) :
    vDual (fun cs => a * g cs) τ = a * vDual g τ := by
  simp only [vDual, Finset.mul_sum]
  congr 1; ext vm
  cases cutStep τ⁻¹ vm <;> simp

/-! ### Section 6: Fast finite dual verification for n = 2, 3, 4 and main proof -/

def sumMask : (m : ℕ) → ((Fin m → Bool) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | m + 1, f =>
    sumMask m (fun g => f (Fin.cons false g)) +
    sumMask m (fun g => f (Fin.cons true g))

lemma sumMask_eq_sum : ∀ (m : ℕ) (f : (Fin m → Bool) → ℕ),
    sumMask m f = ∑ v : Fin m → Bool, f v
  | 0, f => by
    simp only [sumMask, Fintype.sum_unique]
    congr 1
  | m + 1, f => by
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun ⟨b, g⟩ => Fin.cons b g
        invFun := fun v => (v 0, Fin.tail v)
        left_inv := fun ⟨b, g⟩ => by simp [Fin.cons_zero, Fin.tail_cons]
        right_inv := fun v => Fin.cons_self_tail v }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, sumMask, sumMask_eq_sum m, add_comm]

def firstFalseFun {n : ℕ} (p : Fin n → Fin n) (vm : VMask n) : ℕ → Fin n → Option (Fin n)
  | 0, _ => none
  | fuel + 1, x => if vm x then firstFalseFun p vm fuel (p x) else some x

lemma firstFalseFun_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    ∀ fuel x, firstFalseFun σ vm fuel x = firstFalseAux σ vm fuel x
  | 0, _ => rfl
  | fuel + 1, x => by
    simp only [firstFalseFun, firstFalseAux]
    cases vm x <;> simp [firstFalseFun_eq σ vm fuel]

def noAllTrueFun {n : ℕ} (p : Fin n → Fin n) (vm : VMask n) : Bool :=
  (List.finRange n).all fun x => (firstFalseFun p vm n x).isSome

lemma noAllTrueFun_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    noAllTrueFun σ vm = noAllTrueCycle σ vm := by
  simp only [noAllTrueFun, noAllTrueCycle]
  congr 1; funext x
  rw [firstFalseFun_eq]

def cutOptFun {n : ℕ} (p : Fin n → Fin n) (vm : VMask n) : Option (Fin n → Fin n) :=
  if noAllTrueFun p vm then
    some fun r => if vm r then r else (firstFalseFun p vm n (p r)).getD r
  else none

lemma cutOptFun_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (vm : VMask n) :
    cutOptFun σ vm = (cutStep σ vm).map (fun cs r => cs r) := by
  simp only [cutOptFun, cutStep, noAllTrueFun_eq]
  by_cases h : noAllTrueCycle σ vm = true
  · simp only [h, ↓reduceIte, ↓reduceDIte, Option.map_some, Option.some.injEq]
    funext r
    simp only [Equiv.coe_fn_mk, cutFun, firstFalseFun_eq]
  · simp [h]

def isSingleCycleFun {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) : Bool :=
  let r0 : Fin n := ⟨0, hn⟩
  ((List.range (n - 1)).all fun j => decide (p^[j + 1] r0 ≠ r0)) &&
  decide (p^[n] r0 = r0)

lemma isSingleCycleFun_eq {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    isSingleCycleFun hn (fun r => σ r) = isSingleCycleBool hn σ := rfl

/-! #### Case n = 2 -/

def idx2 (p : Fin 2 → Fin 2) : Fin 2 := p 0

def tbl2 (i : Fin 2) (r : Fin 2) : Fin 2 :=
  match i.val, r.val with
  | 0, 0 => 0 | 0, _ => 1
  | _, 0 => 1 | _, _ => 0

def inv2 (i : Fin 2) : Fin 2 := i

lemma perm2_eq_tbl : ∀ a b : Fin 2, a ≠ b →
    let i := idx2 ![a, b]
    tbl2 i 0 = a ∧ tbl2 i 1 = b := by decide

lemma tbl2_inv_left : ∀ (i : Fin 2) (r : Fin 2), tbl2 (inv2 i) (tbl2 i r) = r := by decide

lemma perm2_repr (σ : Equiv.Perm (Fin 2)) (r : Fin 2) : σ r = tbl2 (idx2 σ) r := by
  have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
  have htbl := perm2_eq_tbl (σ 0) (σ 1) hne
  have hidx : idx2 ![σ 0, σ 1] = idx2 σ := rfl
  rw [hidx] at htbl
  fin_cases r
  · exact htbl.1.symm
  · exact htbl.2.symm

lemma perm2_inv_repr (σ : Equiv.Perm (Fin 2)) (r : Fin 2) : σ⁻¹ r = tbl2 (inv2 (idx2 σ)) r := by
  have h1 := tbl2_inv_left (idx2 σ) (σ⁻¹ r)
  rw [← perm2_repr σ (σ⁻¹ r), show σ (σ⁻¹ r) = r from Equiv.apply_symm_apply σ r] at h1
  exact h1.symm

def lift2 (f : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) : ℕ := f (idx2 σ)

def hDual2 (f : Fin 2 → ℕ) (i : Fin 2) : ℕ :=
  sumMask 1 fun hm => f (idx2 fun r => piOddFun hm (tbl2 i (piEvenFun hm r)))

def vDual2 (g : Fin 2 → ℕ) (i : Fin 2) : ℕ :=
  sumMask 2 fun vm =>
    match cutOptFun (tbl2 (inv2 i)) vm with
    | none => 0
    | some cs => g (idx2 cs)

lemma hDual_lift2 (f : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) :
    hDual (lift2 f) σ = hDual2 f (idx2 σ) := by
  simp only [hDual, hDual2, lift2, ← sumMask_eq_sum]
  congr 1; funext hm; congr 1
  have hfn : (fun r => (piOdd hm * σ * piEven hm) r) =
      fun r => piOddFun hm (tbl2 (idx2 σ) (piEvenFun hm r)) := by
    funext r
    simp only [Equiv.Perm.mul_apply, piOdd, piEven, Equiv.coe_fn_mk]
    exact congrArg (piOddFun hm) (perm2_repr σ _)
  exact congrArg idx2 hfn

lemma vDual_lift2 (g : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) :
    vDual (lift2 g) σ = vDual2 g (idx2 σ) := by
  simp only [vDual, vDual2, lift2, ← sumMask_eq_sum]
  congr 1; funext vm
  have hfn : (fun r => σ⁻¹ r) = tbl2 (inv2 (idx2 σ)) := funext (perm2_inv_repr σ)
  rw [← hfn, cutOptFun_eq]
  cases cutStep σ⁻¹ vm <;> rfl

def w0_2 : Fin 2 → ℕ | ⟨0, _⟩ => 0 | _ => 1
def g0_2 : Fin 2 → ℕ | _ => 1
def w1_2 : Fin 2 → ℕ | ⟨0, _⟩ => 1 | _ => 3
def g1_2 : Fin 2 → ℕ | _ => 4

lemma w0_2_eq (σ : Equiv.Perm (Fin 2)) : w0 2 (by decide) σ = lift2 w0_2 σ := by
  have hdec : ∀ i : Fin 2, (if isSingleCycleFun (by decide) (tbl2 i) then 1 else 0) = w0_2 i := by
    decide
  have hfn : (fun r => σ r) = tbl2 (idx2 σ) := funext (perm2_repr σ)
  rw [w0, lift2, ← isSingleCycleFun_eq, hfn]
  exact hdec (idx2 σ)

lemma hDual2_w0 : ∀ i : Fin 2, hDual2 w0_2 i = g0_2 i := by decide
lemma vDual2_g0 : ∀ i : Fin 2, vDual2 g0_2 i = w1_2 i := by decide
lemma hDual2_w1 : ∀ i : Fin 2, hDual2 w1_2 i = g1_2 i := by decide
lemma g1_2_eq : ∀ i : Fin 2, g1_2 i = 4 * g0_2 i := by decide

lemma T2_step (m : ℕ) : T 2 (m + 3) = 4 * T 2 (m + 2) := by
  have hw0 : w0 2 (by decide) = lift2 w0_2 := funext w0_2_eq
  have hg0 : hDual (lift2 w0_2) = lift2 g0_2 := funext fun σ => by
    rw [hDual_lift2, hDual2_w0]; rfl
  have hw1 : stepDual (lift2 w0_2) = lift2 w1_2 := funext fun σ => by
    simp only [stepDual, hg0, vDual_lift2, vDual2_g0]; rfl
  have hg1 : hDual (lift2 w1_2) = lift2 g1_2 := funext fun σ => by
    rw [hDual_lift2, hDual2_w1]; rfl
  have hw2 : stepDual (lift2 w1_2) = fun σ => 4 * lift2 w1_2 σ := funext fun σ => by
    have h4 : lift2 g1_2 = fun cs => 4 * lift2 g0_2 cs := funext fun cs => g1_2_eq (idx2 cs)
    simp only [stepDual, hg1, h4, vDual_const_mul, vDual_lift2, vDual2_g0]; rfl
  rw [T_eq_dot (by decide) (m + 2), T_eq_dot (by decide) (m + 1), hw0,
    dot_countVec_succ, dot_countVec_succ, dot_countVec_succ, hw1, hw2, dot_const_mul]

lemma T2_base1 : T 2 1 = 1 := by
  rw [T_eq_dot (by decide) 0, dot_countVec_zero]
  have hw0 : w0 2 (by decide) = lift2 w0_2 := funext w0_2_eq
  rw [hw0, ← sumMask_eq_sum]
  decide

lemma T2_base2 : T 2 2 = 4 := by
  rw [T_eq_dot (by decide) 1, dot_countVec_succ, dot_countVec_zero]
  have hw0 : w0 2 (by decide) = lift2 w0_2 := funext w0_2_eq
  have hg0 : hDual (lift2 w0_2) = lift2 g0_2 := funext fun σ => by
    rw [hDual_lift2, hDual2_w0]; rfl
  have hw1 : stepDual (lift2 w0_2) = lift2 w1_2 := funext fun σ => by
    simp only [stepDual, hg0, vDual_lift2, vDual2_g0]; rfl
  rw [hw0, hw1, ← sumMask_eq_sum]
  decide

theorem part_n2 : ∀ k : ℕ, 1 ≤ k → T 2 k = 4 ^ (k - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 => exact T2_base1
    | 2 => exact T2_base2
    | m + 3 =>
      rw [T2_step m, ih (m + 2) (by omega) (by omega)]
      rw [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]
      ring

/-! #### Case n = 3 -/

def idx3Nat (a b : Fin 3) : ℕ :=
  a.val * 2 + (b.val - if a.val < b.val then 1 else 0)

def idx3 (p : Fin 3 → Fin 3) : Fin 6 :=
  ⟨idx3Nat (p 0) (p 1) % 6, Nat.mod_lt _ (by decide)⟩

def tbl3 (i : Fin 6) (r : Fin 3) : Fin 3 :=
  match i.val, r.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

def inv3 (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | _ => 5

lemma perm3_eq_tbl : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    let i := idx3 ![a, b, c]
    tbl3 i 0 = a ∧ tbl3 i 1 = b ∧ tbl3 i 2 = c := by decide

lemma tbl3_inv_left : ∀ (i : Fin 6) (r : Fin 3), tbl3 (inv3 i) (tbl3 i r) = r := by decide

lemma perm3_repr (σ : Equiv.Perm (Fin 3)) (r : Fin 3) : σ r = tbl3 (idx3 σ) r := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
  have htbl := perm3_eq_tbl (σ 0) (σ 1) (σ 2) h01 h02 h12
  have hidx : idx3 ![σ 0, σ 1, σ 2] = idx3 σ := rfl
  rw [hidx] at htbl
  fin_cases r
  · exact htbl.1.symm
  · exact htbl.2.1.symm
  · exact htbl.2.2.symm

lemma perm3_inv_repr (σ : Equiv.Perm (Fin 3)) (r : Fin 3) : σ⁻¹ r = tbl3 (inv3 (idx3 σ)) r := by
  have h1 := tbl3_inv_left (idx3 σ) (σ⁻¹ r)
  rw [← perm3_repr σ (σ⁻¹ r), show σ (σ⁻¹ r) = r from Equiv.apply_symm_apply σ r] at h1
  exact h1.symm

def lift3 (f : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) : ℕ := f (idx3 σ)

def hDual3 (f : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  sumMask 2 fun hm => f (idx3 fun r => piOddFun hm (tbl3 i (piEvenFun hm r)))

def vDual3 (g : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  sumMask 3 fun vm =>
    match cutOptFun (tbl3 (inv3 i)) vm with
    | none => 0
    | some cs => g (idx3 cs)

lemma hDual_lift3 (f : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    hDual (lift3 f) σ = hDual3 f (idx3 σ) := by
  simp only [hDual, hDual3, lift3, ← sumMask_eq_sum]
  congr 1; funext hm; congr 1
  have hfn : (fun r => (piOdd hm * σ * piEven hm) r) =
      fun r => piOddFun hm (tbl3 (idx3 σ) (piEvenFun hm r)) := by
    funext r
    simp only [Equiv.Perm.mul_apply, piOdd, piEven, Equiv.coe_fn_mk]
    exact congrArg (piOddFun hm) (perm3_repr σ _)
  exact congrArg idx3 hfn

lemma vDual_lift3 (g : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    vDual (lift3 g) σ = vDual3 g (idx3 σ) := by
  simp only [vDual, vDual3, lift3, ← sumMask_eq_sum]
  congr 1; funext vm
  have hfn : (fun r => σ⁻¹ r) = tbl3 (inv3 (idx3 σ)) := funext (perm3_inv_repr σ)
  rw [← hfn, cutOptFun_eq]
  cases cutStep σ⁻¹ vm <;> rfl

def w0_3 (i : Fin 6) : ℕ := match i.val with | 3 => 1 | 4 => 1 | _ => 0
def g0_3 (i : Fin 6) : ℕ := match i.val with | 3 => 2 | 5 => 2 | _ => 1
def w1_3 (i : Fin 6) : ℕ := match i.val with | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 8 | 4 => 9 | _ => 4
def g1_3 (i : Fin 6) : ℕ := match i.val with | 3 => 24 | 5 => 24 | _ => 16
def w2_3 (i : Fin 6) : ℕ := match i.val with | 0 => 16 | 1 => 48 | 2 => 48 | 3 => 120 | 4 => 128 | _ => 56
def g2_3 (i : Fin 6) : ℕ := match i.val with | 3 => 352 | 5 => 352 | _ => 240

lemma w0_3_eq (σ : Equiv.Perm (Fin 3)) : w0 3 (by decide) σ = lift3 w0_3 σ := by
  have hdec : ∀ i : Fin 6, (if isSingleCycleFun (by decide) (tbl3 i) then 1 else 0) = w0_3 i := by
    decide
  have hfn : (fun r => σ r) = tbl3 (idx3 σ) := funext (perm3_repr σ)
  rw [w0, lift3, ← isSingleCycleFun_eq, hfn]
  exact hdec (idx3 σ)

lemma hDual3_w0 : ∀ i : Fin 6, hDual3 w0_3 i = g0_3 i := by decide
lemma vDual3_g0 : ∀ i : Fin 6, vDual3 g0_3 i = w1_3 i := by decide
lemma hDual3_w1 : ∀ i : Fin 6, hDual3 w1_3 i = g1_3 i := by decide
lemma vDual3_g1 : ∀ i : Fin 6, vDual3 g1_3 i = w2_3 i := by decide
lemma hDual3_w2 : ∀ i : Fin 6, hDual3 w2_3 i = g2_3 i := by decide
lemma g2_3_rel : ∀ i : Fin 6, g2_3 i + 16 * g0_3 i = 16 * g1_3 i := by decide

lemma w0_3_fun : w0 3 (by decide) = lift3 w0_3 := funext w0_3_eq

lemma hDual_w0_3 : hDual (lift3 w0_3) = lift3 g0_3 := funext fun σ => by
  rw [hDual_lift3, hDual3_w0]; rfl

lemma stepDual_w0_3 : stepDual (lift3 w0_3) = lift3 w1_3 := funext fun σ => by
  rw [stepDual, hDual_w0_3, vDual_lift3, vDual3_g0]; rfl

lemma hDual_w1_3 : hDual (lift3 w1_3) = lift3 g1_3 := funext fun σ => by
  rw [hDual_lift3, hDual3_w1]; rfl

lemma stepDual_w1_3 : stepDual (lift3 w1_3) = lift3 w2_3 := funext fun σ => by
  rw [stepDual, hDual_w1_3, vDual_lift3, vDual3_g1]; rfl

lemma hDual_w2_3 : hDual (lift3 w2_3) = lift3 g2_3 := funext fun σ => by
  rw [hDual_lift3, hDual3_w2]; rfl

lemma stepDual_w2_3_rel (σ : Equiv.Perm (Fin 3)) :
    stepDual (lift3 w2_3) σ + 16 * lift3 w1_3 σ = 16 * lift3 w2_3 σ := by
  have hsum : (fun cs => lift3 g2_3 cs + 16 * lift3 g0_3 cs) =
      fun cs => 16 * lift3 g1_3 cs := funext fun cs => g2_3_rel (idx3 cs)
  have h1 := congrFun (congrArg vDual hsum) σ
  rw [vDual_add, vDual_const_mul, vDual_const_mul,
    vDual_lift3 g0_3, vDual3_g0, vDual_lift3 g1_3, vDual3_g1] at h1
  rw [stepDual, hDual_w2_3]
  exact h1

lemma T3_step (m : ℕ) : T 3 (m + 4) + 16 * T 3 (m + 2) = 16 * T 3 (m + 3) := by
  have hT1 : T 3 (m + 2) = dot (countVec 3 m) (lift3 w1_3) := by
    rw [T_eq_dot (by decide) (m + 1), w0_3_fun, dot_countVec_succ, stepDual_w0_3]
  have hT2 : T 3 (m + 3) = dot (countVec 3 m) (lift3 w2_3) := by
    rw [T_eq_dot (by decide) (m + 2), w0_3_fun, dot_countVec_succ, stepDual_w0_3,
      dot_countVec_succ, stepDual_w1_3]
  have hT3 : T 3 (m + 4) = dot (countVec 3 m) (stepDual (lift3 w2_3)) := by
    rw [T_eq_dot (by decide) (m + 3), w0_3_fun, dot_countVec_succ, stepDual_w0_3,
      dot_countVec_succ, stepDual_w1_3, dot_countVec_succ]
  rw [hT3, hT1, hT2, ← dot_const_mul, ← dot_add, ← dot_const_mul]
  exact congrArg (dot (countVec 3 m)) (funext stepDual_w2_3_rel)

lemma T3_base1 : T 3 1 = 1 := by
  rw [T_eq_dot (by decide) 0, dot_countVec_zero, w0_3_fun, ← sumMask_eq_sum]
  decide

lemma T3_base2 : T 3 2 = 16 := by
  rw [T_eq_dot (by decide) 1, dot_countVec_succ, dot_countVec_zero, w0_3_fun, stepDual_w0_3,
    ← sumMask_eq_sum]
  decide

lemma T3_base3 : T 3 3 = 240 := by
  rw [T_eq_dot (by decide) 2, dot_countVec_succ, dot_countVec_succ, dot_countVec_zero, w0_3_fun,
    stepDual_w0_3, stepDual_w1_3, ← sumMask_eq_sum]
  decide

lemma a001353_mono : ∀ k : ℕ, a001353 k ≤ a001353 (k + 1)
  | 0 => by simp [a001353]
  | 1 => by simp [a001353]
  | k + 2 => by
    have ih := a001353_mono (k + 1)
    have ih0 := a001353_mono k
    simp only [a001353]
    omega

lemma a001353_add_rec (k : ℕ) : a001353 (k + 2) + a001353 k = 4 * a001353 (k + 1) := by
  have hle : a001353 k ≤ 4 * a001353 (k + 1) := by
    have := a001353_mono k
    omega
  simp only [a001353]
  omega

theorem part_n3 : ∀ k : ℕ, 1 ≤ k → T 3 k = 4 ^ (k - 1) * a001353 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 => rw [T3_base1]; decide
    | 2 => rw [T3_base2]; decide
    | 3 => rw [T3_base3]; decide
    | m + 4 =>
      have hrec := T3_step m
      rw [ih (m + 2) (by omega) (by omega), ih (m + 3) (by omega) (by omega)] at hrec
      have ha := a001353_add_rec (m + 2)
      have hgoal : 4 ^ (m + 3) * a001353 (m + 4) + 16 * (4 ^ (m + 1) * a001353 (m + 2)) =
          16 * (4 ^ (m + 2) * a001353 (m + 3)) := by
        calc 4 ^ (m + 3) * a001353 (m + 4) + 16 * (4 ^ (m + 1) * a001353 (m + 2))
            = 4 ^ (m + 3) * (a001353 (m + 4) + a001353 (m + 2)) := by ring
          _ = 4 ^ (m + 3) * (4 * a001353 (m + 3)) := by rw [ha]
          _ = 16 * (4 ^ (m + 2) * a001353 (m + 3)) := by ring
      rw [show m + 4 - 1 = m + 3 by omega]
      rw [show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] at hrec
      omega

/-! #### Case n = 4 -/

def idx4Nat (a b c : Fin 4) : ℕ :=
  a.val * 6 +
  (b.val - if a.val < b.val then 1 else 0) * 2 +
  (c.val - (if a.val < c.val then 1 else 0) - (if b.val < c.val then 1 else 0))

def idx4 (p : Fin 4 → Fin 4) : Fin 24 :=
  ⟨idx4Nat (p 0) (p 1) (p 2) % 24, Nat.mod_lt _ (by decide)⟩

def tbl4 (i : Fin 24) (r : Fin 4) : Fin 4 :=
  match i.val, r.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 | 1, _ => 2
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1 | 2, _ => 3
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3 | 3, _ => 1
  | 4, 0 => 0 | 4, 1 => 3 | 4, 2 => 1 | 4, _ => 2
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 2 | 5, _ => 1
  | 6, 0 => 1 | 6, 1 => 0 | 6, 2 => 2 | 6, _ => 3
  | 7, 0 => 1 | 7, 1 => 0 | 7, 2 => 3 | 7, _ => 2
  | 8, 0 => 1 | 8, 1 => 2 | 8, 2 => 0 | 8, _ => 3
  | 9, 0 => 1 | 9, 1 => 2 | 9, 2 => 3 | 9, _ => 0
  | 10, 0 => 1 | 10, 1 => 3 | 10, 2 => 0 | 10, _ => 2
  | 11, 0 => 1 | 11, 1 => 3 | 11, 2 => 2 | 11, _ => 0
  | 12, 0 => 2 | 12, 1 => 0 | 12, 2 => 1 | 12, _ => 3
  | 13, 0 => 2 | 13, 1 => 0 | 13, 2 => 3 | 13, _ => 1
  | 14, 0 => 2 | 14, 1 => 1 | 14, 2 => 0 | 14, _ => 3
  | 15, 0 => 2 | 15, 1 => 1 | 15, 2 => 3 | 15, _ => 0
  | 16, 0 => 2 | 16, 1 => 3 | 16, 2 => 0 | 16, _ => 1
  | 17, 0 => 2 | 17, 1 => 3 | 17, 2 => 1 | 17, _ => 0
  | 18, 0 => 3 | 18, 1 => 0 | 18, 2 => 1 | 18, _ => 2
  | 19, 0 => 3 | 19, 1 => 0 | 19, 2 => 2 | 19, _ => 1
  | 20, 0 => 3 | 20, 1 => 1 | 20, 2 => 0 | 20, _ => 2
  | 21, 0 => 3 | 21, 1 => 1 | 21, 2 => 2 | 21, _ => 0
  | 22, 0 => 3 | 22, 1 => 2 | 22, 2 => 0 | 22, _ => 1
  | _, 0 => 3 | _, 1 => 2 | _, 2 => 1 | _, _ => 0

def inv4 (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5
  | 6 => 6 | 7 => 7 | 8 => 12 | 9 => 18 | 10 => 13 | 11 => 19
  | 12 => 8 | 13 => 10 | 14 => 14 | 15 => 20 | 16 => 16 | 17 => 22
  | 18 => 9 | 19 => 11 | 20 => 15 | 21 => 21 | 22 => 17 | _ => 23

lemma perm4_eq_tbl : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    let i := idx4 ![a, b, c, d]
    tbl4 i 0 = a ∧ tbl4 i 1 = b ∧ tbl4 i 2 = c ∧ tbl4 i 3 = d := by decide

lemma tbl4_inv_left : ∀ (i : Fin 24) (r : Fin 4), tbl4 (inv4 i) (tbl4 i r) = r := by decide

lemma perm4_repr (σ : Equiv.Perm (Fin 4)) (r : Fin 4) : σ r = tbl4 (idx4 σ) r := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
  have h03 : σ 0 ≠ σ 3 := fun h => by have := σ.injective h; simp at this
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
  have h13 : σ 1 ≠ σ 3 := fun h => by have := σ.injective h; simp at this
  have h23 : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; simp at this
  have htbl := perm4_eq_tbl (σ 0) (σ 1) (σ 2) (σ 3) h01 h02 h03 h12 h13 h23
  have hidx : idx4 ![σ 0, σ 1, σ 2, σ 3] = idx4 σ := rfl
  rw [hidx] at htbl
  fin_cases r
  · exact htbl.1.symm
  · exact htbl.2.1.symm
  · exact htbl.2.2.1.symm
  · exact htbl.2.2.2.symm

lemma perm4_inv_repr (σ : Equiv.Perm (Fin 4)) (r : Fin 4) : σ⁻¹ r = tbl4 (inv4 (idx4 σ)) r := by
  have h1 := tbl4_inv_left (idx4 σ) (σ⁻¹ r)
  rw [← perm4_repr σ (σ⁻¹ r), show σ (σ⁻¹ r) = r from Equiv.apply_symm_apply σ r] at h1
  exact h1.symm

def lift4 (f : Fin 24 → ℕ) (σ : Equiv.Perm (Fin 4)) : ℕ := f (idx4 σ)

def hDual4 (f : Fin 24 → ℕ) (i : Fin 24) : ℕ :=
  sumMask 3 fun hm => f (idx4 fun r => piOddFun hm (tbl4 i (piEvenFun hm r)))

def vDual4 (g : Fin 24 → ℕ) (i : Fin 24) : ℕ :=
  sumMask 4 fun vm =>
    match cutOptFun (tbl4 (inv4 i)) vm with
    | none => 0
    | some cs => g (idx4 cs)

lemma hDual_lift4 (f : Fin 24 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    hDual (lift4 f) σ = hDual4 f (idx4 σ) := by
  simp only [hDual, hDual4, lift4, ← sumMask_eq_sum]
  congr 1; funext hm; congr 1
  have hfn : (fun r => (piOdd hm * σ * piEven hm) r) =
      fun r => piOddFun hm (tbl4 (idx4 σ) (piEvenFun hm r)) := by
    funext r
    simp only [Equiv.Perm.mul_apply, piOdd, piEven, Equiv.coe_fn_mk]
    exact congrArg (piOddFun hm) (perm4_repr σ _)
  exact congrArg idx4 hfn

lemma vDual_lift4 (g : Fin 24 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    vDual (lift4 g) σ = vDual4 g (idx4 σ) := by
  simp only [vDual, vDual4, lift4, ← sumMask_eq_sum]
  congr 1; funext vm
  have hfn : (fun r => σ⁻¹ r) = tbl4 (inv4 (idx4 σ)) := funext (perm4_inv_repr σ)
  rw [← hfn, cutOptFun_eq]
  cases cutStep σ⁻¹ vm <;> rfl

def w0_4 (i : Fin 24) : ℕ :=
  match i.val with
  | 9 | 10 | 13 | 17 | 18 | 22 => 1
  | _ => 0

def g0_4 (i : Fin 24) : ℕ :=
  match i.val with
  | 0 | 1 | 2 | 3 | 6 | 7 | 12 | 13 => 1
  | 4 | 5 | 8 | 9 | 14 | 15 | 18 | 19 => 2
  | _ => 3

def w1_4 (i : Fin 24) : ℕ :=
  match i.val with
  | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 9 | 4 => 8 | 5 => 4
  | 6 => 3 | 7 => 9 | 8 => 8 | 9 => 24 | 10 => 21 | 11 => 11
  | 12 => 9 | 13 => 27 | 14 => 4 | 15 => 12 | 16 => 15 | 17 => 25
  | 18 => 24 | 19 => 12 | 20 => 11 | 21 => 5 | 22 => 25 | _ => 15

def g1_4 (i : Fin 24) : ℕ :=
  match i.val with
  | 0 | 1 | 2 | 3 | 6 | 7 | 12 | 13 => 64
  | 4 | 5 | 8 | 9 | 14 | 15 | 18 | 19 => 96
  | _ => 128

def w2_4 (i : Fin 24) : ℕ :=
  match i.val with
  | 0 => 64 | 1 => 192 | 2 => 192 | 3 => 512 | 4 => 480 | 5 => 224
  | 6 => 192 | 7 => 576 | 8 => 480 | 9 => 1248 | 10 => 1152 | 11 => 576
  | 12 => 512 | 13 => 1344 | 14 => 224 | 15 => 608 | 16 => 768 | 17 => 1280
  | 18 => 1248 | 19 => 608 | 20 => 576 | 21 => 256 | 22 => 1280 | _ => 768

def g2_4 (i : Fin 24) : ℕ :=
  match i.val with
  | 0 | 1 | 2 | 3 | 6 | 7 | 12 | 13 => 3584
  | 4 | 5 | 8 | 9 | 14 | 15 | 18 | 19 => 5120
  | _ => 6656

lemma w0_4_eq (σ : Equiv.Perm (Fin 4)) : w0 4 (by decide) σ = lift4 w0_4 σ := by
  have hdec : ∀ i : Fin 24, (if isSingleCycleFun (by decide) (tbl4 i) then 1 else 0) = w0_4 i := by
    decide
  have hfn : (fun r => σ r) = tbl4 (idx4 σ) := funext (perm4_repr σ)
  rw [w0, lift4, ← isSingleCycleFun_eq, hfn]
  exact hdec (idx4 σ)

lemma hDual4_w0 : ∀ i : Fin 24, hDual4 w0_4 i = g0_4 i := by decide
lemma vDual4_g0 : ∀ i : Fin 24, vDual4 g0_4 i = w1_4 i := by decide
lemma hDual4_w1 : ∀ i : Fin 24, hDual4 w1_4 i = g1_4 i := by decide
lemma vDual4_g1 : ∀ i : Fin 24, vDual4 g1_4 i = w2_4 i := by decide
lemma hDual4_w2 : ∀ i : Fin 24, hDual4 w2_4 i = g2_4 i := by decide
lemma g2_4_rel : ∀ i : Fin 24, g2_4 i + 512 * g0_4 i = 64 * g1_4 i := by decide

lemma w0_4_fun : w0 4 (by decide) = lift4 w0_4 := funext w0_4_eq

lemma hDual_w0_4 : hDual (lift4 w0_4) = lift4 g0_4 := funext fun σ => by
  rw [hDual_lift4, hDual4_w0]; rfl

lemma stepDual_w0_4 : stepDual (lift4 w0_4) = lift4 w1_4 := funext fun σ => by
  rw [stepDual, hDual_w0_4, vDual_lift4, vDual4_g0]; rfl

lemma hDual_w1_4 : hDual (lift4 w1_4) = lift4 g1_4 := funext fun σ => by
  rw [hDual_lift4, hDual4_w1]; rfl

lemma stepDual_w1_4 : stepDual (lift4 w1_4) = lift4 w2_4 := funext fun σ => by
  rw [stepDual, hDual_w1_4, vDual_lift4, vDual4_g1]; rfl

lemma hDual_w2_4 : hDual (lift4 w2_4) = lift4 g2_4 := funext fun σ => by
  rw [hDual_lift4, hDual4_w2]; rfl

lemma stepDual_w2_4_rel (σ : Equiv.Perm (Fin 4)) :
    stepDual (lift4 w2_4) σ + 512 * lift4 w1_4 σ = 64 * lift4 w2_4 σ := by
  have hsum : (fun cs => lift4 g2_4 cs + 512 * lift4 g0_4 cs) =
      fun cs => 64 * lift4 g1_4 cs := funext fun cs => g2_4_rel (idx4 cs)
  have h1 := congrFun (congrArg vDual hsum) σ
  rw [vDual_add, vDual_const_mul, vDual_const_mul,
    vDual_lift4 g0_4, vDual4_g0, vDual_lift4 g1_4, vDual4_g1] at h1
  rw [stepDual, hDual_w2_4]
  exact h1

lemma T4_step (m : ℕ) : T 4 (m + 4) + 512 * T 4 (m + 2) = 64 * T 4 (m + 3) := by
  have hT1 : T 4 (m + 2) = dot (countVec 4 m) (lift4 w1_4) := by
    rw [T_eq_dot (by decide) (m + 1), w0_4_fun, dot_countVec_succ, stepDual_w0_4]
  have hT2 : T 4 (m + 3) = dot (countVec 4 m) (lift4 w2_4) := by
    rw [T_eq_dot (by decide) (m + 2), w0_4_fun, dot_countVec_succ, stepDual_w0_4,
      dot_countVec_succ, stepDual_w1_4]
  have hT3 : T 4 (m + 4) = dot (countVec 4 m) (stepDual (lift4 w2_4)) := by
    rw [T_eq_dot (by decide) (m + 3), w0_4_fun, dot_countVec_succ, stepDual_w0_4,
      dot_countVec_succ, stepDual_w1_4, dot_countVec_succ]
  rw [hT3, hT1, hT2, ← dot_const_mul, ← dot_add, ← dot_const_mul]
  exact congrArg (dot (countVec 4 m)) (funext stepDual_w2_4_rel)

theorem part_n4 : ∀ k : ℕ, 4 ≤ k → T 4 k + 512 * T 4 (k - 2) = 64 * T 4 (k - 1) := by
  intro k hk
  have h := T4_step (k - 4)
  have h1 : k - 4 + 4 = k := by omega
  have h2 : k - 4 + 2 = k - 2 := by omega
  have h3 : k - 4 + 3 = k - 1 := by omega
  rwa [h1, h2, h3] at h

end OMA.P_oeis_a400778

theorem OMA.solution : type_of% @OMA.S_oeis_a400778.main :=
  ⟨OMA.P_oeis_a400778.part_n2, OMA.P_oeis_a400778.part_n3, OMA.P_oeis_a400778.part_n4⟩
