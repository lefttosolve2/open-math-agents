import OMAStatements.S_oeis_a190314
import Mathlib

/-!
# Proof of OEIS A190314

We prove Velin Yanev's integral formula for `a n = ∑ f : Fin n → Fin n, cycles f` (`n > 0`):
`(a n : ℝ) = (n : ℝ) ^ n * ∫ t in Set.Ioi (0 : ℝ), ((t + 1) ^ n - 1) / (t * Real.exp ((n : ℝ) * t))`.

The proof has two parts:
1. Combinatorial double counting: a nonempty subset `S ⊆ Fin n` of size `k` is a cycle of `f`
   iff `f` restricts to a single `k`-cycle on `S` (`(k - 1)!` choices) and is arbitrary outside `S`
   (`n ^ (n - k)` choices). Summing over all nonempty `S` grouped by `k = S.card` gives
   `a n = ∑ k ∈ Finset.Icc 1 n, Nat.choose n k * (k - 1).factorial * n ^ (n - k)`.
2. Analytic evaluation: expanding `(t + 1) ^ n - 1` by the binomial theorem and integrating
   term-by-term using `∫ t in Set.Ioi 0, t ^ m * Real.exp (-c * t) = m! / c ^ (m + 1)` yields the
   same finite sum after multiplying by `n ^ n`.
-/

namespace OMA.P_oeis_a190314

open OMA.S_oeis_a190314 Filter MeasureTheory

/-! ### Part 1: Combinatorial double-counting formula -/

private noncomputable def cyclesSet {n : ℕ} (f : Fin n → Fin n) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.filter (fun x => ∃ k : ℕ, 0 < k ∧ f^[k] x = x)).image
    (fun x => Finset.univ.filter (fun y => ∃ k : ℕ, f^[k] x = y))

private def IsCycle {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, f x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, ∃ k : ℕ, f^[k] x = y)

private lemma iterate_mul_eq_self {α : Type*} {f : α → α} {x : α} {m : ℕ}
    (hm : f^[m] x = x) : ∀ q : ℕ, f^[q * m] x = x
  | 0 => by simp
  | q + 1 => by
    rw [Nat.add_mul, one_mul, Function.iterate_add_apply, hm, iterate_mul_eq_self hm q]

private lemma iterate_mem_of_mapsTo {α : Type*} {f : α → α} {S : Finset α}
    (hmaps : ∀ x ∈ S, f x ∈ S) {x : α} (hx : x ∈ S) : ∀ k : ℕ, f^[k] x ∈ S
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hmaps _ (iterate_mem_of_mapsTo hmaps hx k)

private lemma mem_cyclesSet_iff {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n)) :
    S ∈ cyclesSet f ↔ IsCycle f S := by
  classical
  unfold cyclesSet IsCycle
  constructor
  · intro hS
    rcases Finset.mem_image.mp hS with ⟨x₀, hx₀, rfl⟩
    rw [Finset.mem_filter] at hx₀
    rcases hx₀ with ⟨_, m, hm_pos, hm_eq⟩
    refine ⟨⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨_, k, rfl⟩
      exact ⟨Finset.mem_univ _, k + 1, Function.iterate_succ_apply' f k x₀⟩
    · intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      rcases hx with ⟨_, a, rfl⟩
      rcases hy with ⟨_, b, rfl⟩
      have hle : a ≤ a * m + b := by
        have : a ≤ a * m := Nat.le_mul_of_pos_right a hm_pos
        omega
      refine ⟨a * m + b - a, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, Nat.add_comm (a * m) b,
        Function.iterate_add_apply, iterate_mul_eq_self hm_eq a]
  · rintro ⟨⟨x₀, hx₀⟩, hmaps, htrans⟩
    rw [Finset.mem_image]
    refine ⟨x₀, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases htrans (f x₀) (hmaps x₀ hx₀) x₀ hx₀ with ⟨k, hk⟩
      exact ⟨k + 1, Nat.succ_pos k, by rw [Function.iterate_succ_apply, hk]⟩
    · ext y
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        exact iterate_mem_of_mapsTo hmaps hx₀ k
      · intro hy
        exact htrans x₀ hx₀ y hy

private lemma transitive_bijective {α : Type*} [Finite α] {g : α → α}
    (hg : ∀ x y : α, ∃ m : ℕ, g^[m] x = y) : Function.Bijective g := by
  have hsurj : Function.Surjective g := by
    intro y
    rcases hg (g y) y with ⟨m, hm⟩
    refine ⟨g^[m] y, ?_⟩
    rw [← Function.iterate_succ_apply' g m y, Function.iterate_succ_apply, hm]
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma transitive_minimalPeriod_eq_card {α : Type*} [Fintype α] {g : α → α}
    (hg : ∀ x y : α, ∃ m : ℕ, g^[m] x = y) (x₀ : α) :
    Function.minimalPeriod g x₀ = Fintype.card α := by
  have hbij := transitive_bijective hg
  have hper : x₀ ∈ Function.periodicPts g := by
    rcases hg (g x₀) x₀ with ⟨m, hm⟩
    exact ⟨m + 1, Nat.succ_pos m, by change g^[m + 1] x₀ = x₀; rw [Function.iterate_succ_apply, hm]⟩
  have hpos : 0 < Function.minimalPeriod g x₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  set d := Function.minimalPeriod g x₀
  have hlt_absurd : ∀ a b : Fin d, g^[a.1] x₀ = g^[b.1] x₀ → a.1 < b.1 → False := by
    intro a b hab hlt
    have hsub : g^[b.1 - a.1] x₀ = x₀ := by
      apply hbij.1.iterate a.1
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hab.symm
    have hd_le : d ≤ b.1 - a.1 :=
      Function.IsPeriodicPt.minimalPeriod_le (by omega) hsub
    have hb : b.1 < d := b.2
    omega
  have hfun_bij : Function.Bijective (fun i : Fin d => g^[i.1] x₀) := by
    constructor
    · intro i j hij
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hlt_absurd i j hij hlt
      · exact hlt_absurd j i hij.symm hlt
    · intro y
      rcases hg x₀ y with ⟨m, rfl⟩
      refine ⟨⟨m % d, Nat.mod_lt m hpos⟩, ?_⟩
      exact Function.iterate_mod_minimalPeriod_eq
  have hcard := Fintype.card_of_bijective hfun_bij
  simpa using hcard

open Classical in
private lemma card_transitive_endofun {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    Fintype.card {g : α → α // ∀ x y : α, ∃ m : ℕ, g^[m] x = y} =
      (Fintype.card α - 1).factorial := by
  set k := Fintype.card α
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨x₀⟩
  let toEquiv : {g : α → α // ∀ x y : α, ∃ m : ℕ, g^[m] x = y} → (Fin (k - 1) ≃ {y : α // y ≠ x₀}) :=
    fun ⟨g, hg⟩ => by
      have hd : Function.minimalPeriod g x₀ = k := transitive_minimalPeriod_eq_card hg x₀
      have hbij := transitive_bijective hg
      have hlt_absurd : ∀ a b : ℕ, a < b → b < k → g^[a] x₀ = g^[b] x₀ → False := by
        intro a b hab hbk hEq
        have hsub : g^[b - a] x₀ = x₀ := by
          apply hbij.1.iterate a
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hab)]
          exact hEq.symm
        have hd_le : k ≤ b - a := by
          rw [← hd]
          exact Function.IsPeriodicPt.minimalPeriod_le (by omega) hsub
        omega
      have hinj : ∀ i j : ℕ, i < k → j < k → g^[i] x₀ = g^[j] x₀ → i = j := by
        intro i j hi hj hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hlt_absurd i j hlt hj hij
        · exact hlt_absurd j i hlt hi hij.symm
      refine Equiv.ofBijective (fun i : Fin (k - 1) => ⟨g^[i.1 + 1] x₀, ?_⟩) ?_
      · intro h0
        have hi : i.1 < k - 1 := i.2
        have := hinj (i.1 + 1) 0 (by omega) hk_pos (by simpa using h0)
        omega
      · have hinj_f : Function.Injective (fun i : Fin (k - 1) =>
            (⟨g^[i.1 + 1] x₀, fun h0 => by
              have hi : i.1 < k - 1 := i.2
              have := hinj (i.1 + 1) 0 (by omega) hk_pos (by simpa using h0)
              omega⟩ : {y : α // y ≠ x₀})) := by
          intro i j hij
          ext
          have hi : i.1 < k - 1 := i.2
          have hj : j.1 < k - 1 := j.2
          have hval : g^[i.1 + 1] x₀ = g^[j.1 + 1] x₀ := congrArg Subtype.val hij
          have := hinj (i.1 + 1) (j.1 + 1) (by omega) (by omega) hval
          omega
        refine ⟨hinj_f, ?_⟩
        have hcard_eq : Fintype.card (Fin (k - 1)) = Fintype.card {y : α // y ≠ x₀} := by
          rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_f, hcard_eq⟩ |>.2
  let extEquiv : (Fin (k - 1) ≃ {y : α // y ≠ x₀}) → (Fin k ≃ α) := fun σ => by
    let f : Fin k → α := fun i =>
      if h : i.1 = 0 then x₀ else (σ ⟨i.1 - 1, by have := i.2; omega⟩).1
    have hbij : Function.Bijective f := by
      have hinj : Function.Injective f := by
        intro i j hij
        ext
        have hi_lt : i.1 < k := i.2
        have hj_lt : j.1 < k := j.2
        dsimp [f] at hij
        split_ifs at hij with hi hj hj
        · omega
        · exact absurd hij.symm (σ ⟨j.1 - 1, by omega⟩).2
        · exact absurd hij (σ ⟨i.1 - 1, by omega⟩).2
        · have hsub : (⟨i.1 - 1, by omega⟩ : Fin (k - 1)) = ⟨j.1 - 1, by omega⟩ :=
            σ.injective (Subtype.ext hij)
          have := congrArg Fin.val hsub
          dsimp at this
          omega
      exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [k]⟩
    exact Equiv.ofBijective f hbij
  have hext_zero : ∀ σ, extEquiv σ ⟨0, hk_pos⟩ = x₀ := fun σ => by
    simp [extEquiv]
  have hext_succ : ∀ σ (i : Fin (k - 1)), extEquiv σ ⟨i.1 + 1, by have := i.2; omega⟩ = (σ i).1 :=
    fun σ i => by simp [extEquiv]
  let ofEquiv : (Fin (k - 1) ≃ {y : α // y ≠ x₀}) → {g : α → α // ∀ x y : α, ∃ m : ℕ, g^[m] x = y} :=
    fun σ => by
      let e := extEquiv σ
      let g : α → α := fun y => e ⟨((e.symm y).1 + 1) % k, Nat.mod_lt _ hk_pos⟩
      have hiter : ∀ (m : ℕ) (i : Fin k), g^[m] (e i) = e ⟨(i.1 + m) % k, Nat.mod_lt _ hk_pos⟩ := by
        intro m
        induction m with
        | zero =>
          intro i
          simp [Nat.mod_eq_of_lt i.2]
        | succ m ih =>
          intro i
          rw [Function.iterate_succ_apply', ih]
          dsimp [g]
          rw [Equiv.symm_apply_apply]
          congr 1
          ext
          dsimp
          rw [Nat.mod_add_mod, Nat.add_assoc]
      refine ⟨g, ?_⟩
      intro x y
      set i := e.symm x
      set j := e.symm y
      refine ⟨k - i.1 + j.1, ?_⟩
      have hx : x = e i := (e.apply_symm_apply x).symm
      rw [hx, hiter]
      have hmod : (i.1 + (k - i.1 + j.1)) % k = j.1 := by
        rw [← Nat.add_assoc, Nat.add_sub_of_le (le_of_lt i.2), Nat.add_mod_left,
          Nat.mod_eq_of_lt j.2]
      have hfin : (⟨(i.1 + (k - i.1 + j.1)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = j :=
        Fin.ext hmod
      rw [hfin]
      exact e.apply_symm_apply y
  have hleft : Function.LeftInverse ofEquiv toEquiv := by
    rintro ⟨g, hg⟩
    ext y
    set σ := toEquiv ⟨g, hg⟩
    set e := extEquiv σ
    have he_eq : ∀ i : Fin k, e i = g^[i.1] x₀ := by
      intro i
      have hi_lt : i.1 < k := i.2
      by_cases hi : i.1 = 0
      · have : i = ⟨0, hk_pos⟩ := Fin.ext hi
        rw [this, hext_zero]
        rfl
      · have : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, hext_succ σ ⟨i.1 - 1, by omega⟩]
        simp only [σ, toEquiv]
        rfl
    have hd : Function.minimalPeriod g x₀ = k := transitive_minimalPeriod_eq_card hg x₀
    have hgk : g^[k] x₀ = x₀ := by
      rw [← hd]
      exact Function.iterate_minimalPeriod
    set i := e.symm y
    have hi_lt : i.1 < k := i.2
    have hy : y = g^[i.1] x₀ := by
      rw [← he_eq i]
      exact (e.apply_symm_apply y).symm
    change e ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = g y
    rw [he_eq, hy, ← Function.iterate_succ_apply' g i.1 x₀]
    dsimp only
    by_cases hlt : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = k := by omega
      rw [Nat.succ_eq_add_one, heq, Nat.mod_self, hgk]
      rfl
  have hright : Function.RightInverse ofEquiv toEquiv := by
    intro σ
    ext i
    have hi_lt : i.1 < k - 1 := i.2
    set e := extEquiv σ
    set g := (ofEquiv σ).1
    have hiter : ∀ (m : ℕ) (j : Fin k), g^[m] (e j) = e ⟨(j.1 + m) % k, Nat.mod_lt _ hk_pos⟩ := by
      intro m
      induction m with
      | zero =>
        intro j
        simp [Nat.mod_eq_of_lt j.2]
      | succ m ih =>
        intro j
        rw [Function.iterate_succ_apply', ih]
        change e ⟨((e.symm (e ⟨(j.1 + m) % k, Nat.mod_lt _ hk_pos⟩)).1 + 1) % k, _⟩ = _
        rw [Equiv.symm_apply_apply]
        congr 1
        ext
        dsimp
        rw [Nat.mod_add_mod, Nat.add_assoc]
    change g^[i.1 + 1] x₀ = (σ i).1
    conv_lhs => rw [← hext_zero σ]
    rw [hiter]
    have hmod : (0 + (i.1 + 1)) % k = i.1 + 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(0 + (i.1 + 1)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext hmod
    rw [hfin, hext_succ σ i]
  have hequiv : {g : α → α // ∀ x y : α, ∃ m : ℕ, g^[m] x = y} ≃ (Fin (k - 1) ≃ {y : α // y ≠ x₀}) :=
    ⟨toEquiv, ofEquiv, hleft, hright⟩
  rw [Fintype.card_congr hequiv]
  have hcard_eq : Fintype.card (Fin (k - 1)) = Fintype.card {y : α // y ≠ x₀} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let e0 : Fin (k - 1) ≃ {y : α // y ≠ x₀} := Fintype.equivOfCardEq hcard_eq
  have hperm : (Fin (k - 1) ≃ {y : α // y ≠ x₀}) ≃ Equiv.Perm (Fin (k - 1)) :=
    Equiv.equivCongr (Equiv.refl _) e0.symm
  rw [Fintype.card_congr hperm, Fintype.card_perm, Fintype.card_fin]

open Classical in
private lemma card_filter_isCycle {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    (Finset.univ.filter (fun f : Fin n → Fin n => IsCycle f S)).card =
      (S.card - 1).factorial * n ^ (n - S.card) := by
  rw [← Fintype.card_subtype]
  let toProd : {f : Fin n → Fin n // IsCycle f S} →
      {g : S → S // ∀ x y : S, ∃ m : ℕ, g^[m] x = y} × ({x : Fin n // x ∉ S} → Fin n) :=
    fun ⟨f, _, hmaps, htrans⟩ =>
      let g : S → S := fun x => ⟨f x.1, hmaps x.1 x.2⟩
      have hg_iter : ∀ (m : ℕ) (x : S), (g^[m] x).1 = f^[m] x.1 := by
        intro m
        induction m with
        | zero => intro x; rfl
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact congrArg f (ih x)
      (⟨g, fun x y => by
          rcases htrans x.1 x.2 y.1 y.2 with ⟨m, hm⟩
          exact ⟨m, Subtype.ext (by rw [hg_iter, hm])⟩⟩,
        fun x => f x.1)
  let ofProd : {g : S → S // ∀ x y : S, ∃ m : ℕ, g^[m] x = y} × ({x : Fin n // x ∉ S} → Fin n) →
      {f : Fin n → Fin n // IsCycle f S} :=
    fun ⟨⟨g, hg⟩, h⟩ =>
      let f : Fin n → Fin n := fun x => if hx : x ∈ S then (g ⟨x, hx⟩).1 else h ⟨x, hx⟩
      have hf_maps : ∀ x ∈ S, f x ∈ S := by
        intro x hx
        simp [f, hx]
      have hf_iter : ∀ (m : ℕ) (x : S), f^[m] x.1 = (g^[m] x).1 := by
        intro m
        induction m with
        | zero => intro x; rfl
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp [f]
      ⟨f, hS, hf_maps, fun x hx y hy => by
        rcases hg ⟨x, hx⟩ ⟨y, hy⟩ with ⟨m, hm⟩
        exact ⟨m, by rw [hf_iter m ⟨x, hx⟩, hm]⟩⟩
  have hequiv : {f : Fin n → Fin n // IsCycle f S} ≃
      {g : S → S // ∀ x y : S, ∃ m : ℕ, g^[m] x = y} × ({x : Fin n // x ∉ S} → Fin n) :=
    ⟨toProd, ofProd,
      fun ⟨f, h1, h2, h3⟩ => by
        ext x
        dsimp [toProd, ofProd]
        split_ifs <;> rfl,
      fun ⟨⟨g, _⟩, h⟩ => by
        ext x
        · simp [toProd, ofProd]
        · simp [toProd, ofProd, x.2]⟩
  rw [Fintype.card_congr hequiv, Fintype.card_prod]
  rcases hS with ⟨x₀, hx₀⟩
  rw [card_transitive_endofun (⟨x₀, hx₀⟩ : S), Fintype.card_coe]
  rw [Fintype.card_fun, Fintype.card_fin]
  have hcompl : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [hcompl]

private lemma a_eq_sum (n : ℕ) :
    a n = ∑ k ∈ Finset.Icc 1 n, Nat.choose n k * (k - 1).factorial * n ^ (n - k) := by
  classical
  unfold a
  have hcycles : ∀ f : Fin n → Fin n, cycles f = (cyclesSet f).card := fun _ => rfl
  simp_rw [hcycles]
  have hcard : ∀ f : Fin n → Fin n,
      (cyclesSet f).card =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
          if IsCycle f S then 1 else 0 := by
    intro f
    rw [← Finset.card_filter]
    congr 1
    ext S
    rw [Finset.mem_filter, Finset.mem_filter, mem_cyclesSet_iff]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
      (∑ f : Fin n → Fin n, if IsCycle f S then 1 else 0) =
        (S.card - 1).factorial * n ^ (n - S.card) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [← Finset.card_filter, card_filter_isCycle S hS.2]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hfiber : ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).filter
        (fun S => S.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, Finset.nonempty_iff_ne_empty]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by intro hemp; subst hemp; simp at h; omega, h⟩
    rw [hfiber]
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_assoc]
  · intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_Icc]
    refine ⟨Finset.Nonempty.card_pos hS.2, ?_⟩
    simpa using Finset.card_le_univ S

/-! ### Part 2: Elementary Gamma integral and binomial expansion -/

private noncomputable def gammaAntideriv (c : ℝ) : ℕ → ℝ → ℝ
  | 0, t => -Real.exp (-c * t) / c
  | m + 1, t => -(t ^ (m + 1) * Real.exp (-c * t)) / c + ((m + 1 : ℝ) / c) * gammaAntideriv c m t

private lemma gammaAntideriv_hasDerivAt {c : ℝ} (hc : 0 < c) :
    ∀ (m : ℕ) (t : ℝ), HasDerivAt (gammaAntideriv c m) (t ^ m * Real.exp (-c * t)) t
  | 0, t => by
    change HasDerivAt (fun x : ℝ => -Real.exp (-c * x) / c) (t ^ 0 * Real.exp (-c * t)) t
    have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) t :=
      h1.exp
    have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-c * x) / c)
        (-(Real.exp (-c * t) * (-c)) / c) t :=
      (h2.neg).div_const c
    convert h3 using 1
    field_simp [hc.ne']
  | m + 1, t => by
    change HasDerivAt
      (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-c * x)) / c + ((m + 1 : ℝ) / c) * gammaAntideriv c m x)
      (t ^ (m + 1) * Real.exp (-c * t)) t
    have hpow : HasDerivAt (fun x : ℝ => x ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := by
      simpa using hasDerivAt_pow (m + 1) t
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) t := by
      have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact h1.exp
    have hprod : HasDerivAt (fun x : ℝ => x ^ (m + 1) * Real.exp (-c * x))
        ((m + 1 : ℝ) * t ^ m * Real.exp (-c * t) + t ^ (m + 1) * (Real.exp (-c * t) * (-c))) t :=
      hpow.mul hexp
    have hfirst : HasDerivAt (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-c * x)) / c)
        (-((m + 1 : ℝ) * t ^ m * Real.exp (-c * t) + t ^ (m + 1) * (Real.exp (-c * t) * (-c))) / c) t :=
      (hprod.neg).div_const c
    have hsecond : HasDerivAt (fun x : ℝ => ((m + 1 : ℝ) / c) * gammaAntideriv c m x)
        (((m + 1 : ℝ) / c) * (t ^ m * Real.exp (-c * t))) t :=
      (gammaAntideriv_hasDerivAt hc m t).const_mul ((m + 1 : ℝ) / c)
    have hval : -((m + 1 : ℝ) * t ^ m * Real.exp (-c * t) +
        t ^ (m + 1) * (Real.exp (-c * t) * (-c))) / c +
        ((m + 1 : ℝ) / c) * (t ^ m * Real.exp (-c * t)) = t ^ (m + 1) * Real.exp (-c * t) := by
      field_simp [hc.ne']
      ring
    rw [← hval]
    exact hfirst.add hsecond

private lemma gammaAntideriv_zero {c : ℝ} (hc : 0 < c) :
    ∀ m : ℕ, gammaAntideriv c m 0 = -((m.factorial : ℝ) / c ^ (m + 1))
  | 0 => by
    simp [gammaAntideriv]
    ring
  | m + 1 => by
    rw [gammaAntideriv, gammaAntideriv_zero hc m]
    simp only [zero_pow (Nat.succ_ne_zero m), zero_mul, neg_zero, zero_div, zero_add]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hc.ne']
    ring

private lemma tendsto_pow_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Tendsto (fun t : ℝ => t ^ m * Real.exp (-c * t)) atTop (nhds 0) := by
  have hct : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have h1 : Tendsto (fun t : ℝ => (c * t) ^ m * Real.exp (-(c * t))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hct
  have h2 : Tendsto (fun t : ℝ => ((c * t) ^ m * Real.exp (-(c * t))) / c ^ m) atTop (nhds (0 / c ^ m)) :=
    h1.div_const (c ^ m)
  rw [zero_div] at h2
  refine h2.congr (fun t => ?_)
  have hcm : c ^ m ≠ 0 := pow_ne_zero m hc.ne'
  rw [mul_pow, neg_mul]
  field_simp [hcm]

private lemma gammaAntideriv_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    ∀ m : ℕ, Tendsto (gammaAntideriv c m) atTop (nhds 0)
  | 0 => by
    have h0 := tendsto_pow_mul_exp_neg_mul_atTop hc 0
    simp only [pow_zero, one_mul] at h0
    have h1 := (h0.neg).div_const c
    simpa [gammaAntideriv] using h1
  | m + 1 => by
    have h1 : Tendsto (fun t : ℝ => -(t ^ (m + 1) * Real.exp (-c * t)) / c) atTop (nhds 0) := by
      simpa using ((tendsto_pow_mul_exp_neg_mul_atTop hc (m + 1)).neg).div_const c
    have h2 : Tendsto (fun t : ℝ => ((m + 1 : ℝ) / c) * gammaAntideriv c m t) atTop (nhds 0) := by
      simpa using (gammaAntideriv_tendsto_atTop hc m).const_mul ((m + 1 : ℝ) / c)
    simpa [gammaAntideriv] using h1.add h2

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-c * t)) (Set.Ioi 0) := by
  have hcont : Continuous (gammaAntideriv c m) :=
    continuous_iff_continuousAt.mpr (fun t => (gammaAntideriv_hasDerivAt hc m t).continuousAt)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun t _ => gammaAntideriv_hasDerivAt hc m t)
    (fun t ht => mul_nonneg (pow_nonneg (le_of_lt ht) m) (Real.exp_pos _).le)
    (gammaAntideriv_tendsto_atTop hc m)

private lemma integral_pow_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-c * t) = (m.factorial : ℝ) / c ^ (m + 1) := by
  have hcont : Continuous (gammaAntideriv c m) :=
    continuous_iff_continuousAt.mpr (fun t => (gammaAntideriv_hasDerivAt hc m t).continuousAt)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt
    (fun t _ => gammaAntideriv_hasDerivAt hc m t)
    (fun t ht => mul_nonneg (pow_nonneg (le_of_lt ht) m) (Real.exp_pos _).le)
    (gammaAntideriv_tendsto_atTop hc m)]
  rw [gammaAntideriv_zero hc m, zero_sub, neg_neg]

private lemma integrand_eq_sum {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ((t + 1) ^ n - 1) / (t * Real.exp ((n : ℝ) * t)) =
      ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) * (t ^ (k - 1) * Real.exp (-(n : ℝ) * t)) := by
  have hpow : (t + 1) ^ n - 1 = ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) * t ^ k := by
    rw [add_pow]
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_comm]
  rw [hpow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have ht_ne : t ≠ 0 := ht.ne'
  have hexp_ne : Real.exp ((n : ℝ) * t) ≠ 0 := (Real.exp_pos _).ne'
  have hpow_k : t ^ k = t * t ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk.1, pow_succ, mul_comm]
  rw [hpow_k, neg_mul, Real.exp_neg]
  field_simp [ht_ne, hexp_ne]

end OMA.P_oeis_a190314

theorem OMA.solution : type_of% @OMA.S_oeis_a190314.main := by
  intro n hn
  open OMA.S_oeis_a190314 OMA.P_oeis_a190314 in
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), ((t + 1) ^ n - 1) / (t * Real.exp ((n : ℝ) * t)) =
      ∫ t in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) * (t ^ (k - 1) * Real.exp (-(n : ℝ) * t)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => integrand_eq_sum ht)
  rw [hcongr]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul]
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (Nat.choose n k : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) * Real.exp (-(n : ℝ) * t) =
          (Nat.choose n k : ℝ) * (((k - 1).factorial : ℝ) / (n : ℝ) ^ k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [integral_pow_mul_exp_neg_mul_Ioi hn_pos (k - 1), Nat.sub_add_cancel hk.1]
    rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
    rw [a_eq_sum n]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hpow_split : (n : ℝ) ^ n = (n : ℝ) ^ (n - k) * (n : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hnk_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
    rw [hpow_split]
    field_simp [hnk_ne]
  · intro k _
    exact (integrableOn_pow_mul_exp_neg_mul_Ioi hn_pos (k - 1)).const_mul _
