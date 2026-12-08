import OMAReductions.R_arxiv_2110_02175_R1_H4_R1

/-!
# Proof of `arxiv-2110.02175.R1.H4.R1.H1`

We prove both halves of `H1` for `3 ≤ t` and `2 * t ≤ k`:
1. **Support vanishing:** For fixed-point-free involutions `σ, τ`, `σ` maps every cycle of
   `σ * τ` to a disjoint cycle of `σ * τ`. Hence if a `2t`-element set `S` is invariant under
   both `σ` and `τ`, every cycle of `σ * τ` has length `≤ max t (k - t) = k - t`, so
   `k - max ((σ * τ).cycleType.sup) 1 ≥ t` and every term of the kernel sum (`r < s ≤ t`) vanishes.
2. **Row sum:** Conjugating `σ` to the canonical involution `flip k : (i, b) ↦ (i, b + 1)` on
   `Fin k × Fin 2`, for `r < t ≤ k / 2` the condition `k - max ((σ * τ).cycleType.sup) 1 = r`
   is equivalent to having a unique pair of `(k - r)`-cycles (`m = k - r > k / 2`).
   Counting single alternating `2m`-cycles via edge contraction `C(m + 1) = 2 m C(m)` gives
   `C(m) = (m - 1)! * 2 ^ (m - 1)`, so the `r`-fiber has size
   `N(k, r) = C(k, k - r) * (k - r - 1)! * 2 ^ (k - r - 1) * (2r - 1)!!`.
   A partial-fraction polynomial identity over `ℚ[X]` shows each `s`-term telescopes to
   `f(k, s) - f(k, s - 1)` where `f(k, s) = (2k - 1)!! / ((2s - 1)!! (2k - 2s - 1)!!)`.
-/

-- Step arxiv-2110.02175.R1.H4.R1.H1
-- Credit: @josephabickel

namespace Arxiv2110H4R1H1Proof

noncomputable section

open OMA.S_arxiv_2110_02175 OMA.R_arxiv_2110_02175_R1_H4_R1
open Finset Polynomial
open scoped BigOperators Classical

/-! ### Section 1: Orbits and `cycleType` for pairs of fixed-point-free involutions -/

private def IsFPFInv {α : Type*} (σ : Equiv.Perm α) : Prop :=
  σ * σ = 1 ∧ ∀ x, σ x ≠ x

private lemma isFPFInv_apply_apply {α : Type*} {σ : Equiv.Perm α} (hσ : IsFPFInv σ) (x : α) :
    σ (σ x) = x := by
  have h := Equiv.Perm.ext_iff.mp hσ.1 x
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h

private lemma isFPFInv_inv {α : Type*} {σ : Equiv.Perm α} (hσ : IsFPFInv σ) :
    σ⁻¹ = σ :=
  inv_eq_of_mul_eq_one_right hσ.1

private def orbit {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter fun y => π.SameCycle x y

private lemma mem_orbit {α : Type*} [Fintype α] [DecidableEq α] {π : Equiv.Perm α} {x y : α} :
    y ∈ orbit π x ↔ π.SameCycle x y := by
  simp [orbit]

private lemma mem_orbit_self {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (x : α) :
    x ∈ orbit π x :=
  mem_orbit.mpr (Equiv.Perm.SameCycle.refl π x)

private lemma orbit_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α] {π : Equiv.Perm α}
    {x y : α} (h : π.SameCycle x y) : orbit π x = orbit π y := by
  ext z
  simp only [mem_orbit]
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

private lemma orbit_disjoint_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {x y : α} (h : ¬ π.SameCycle x y) :
    Disjoint (orbit π x) (orbit π y) := by
  refine Finset.disjoint_left.mpr fun z hzx hzy => h ?_
  exact (mem_orbit.mp hzx).trans (mem_orbit.mp hzy).symm

private lemma sameCycle_exists_nat_pow {α : Type*} [Fintype α] {π : Equiv.Perm α} {x y : α}
    (h : π.SameCycle x y) : ∃ n : ℕ, (π ^ n) x = y := by
  obtain ⟨k, rfl⟩ := h
  have hord : 0 < orderOf π := orderOf_pos π
  have hmod_nn : 0 ≤ k % (orderOf π : ℤ) := Int.emod_nonneg k (by exact_mod_cast hord.ne')
  refine ⟨(k % (orderOf π : ℤ)).toNat, ?_⟩
  have hpow : π ^ (k % (orderOf π : ℤ)).toNat = π ^ k := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn]
    exact zpow_mod_orderOf π k
  rw [hpow]

private lemma sigma_conj_prod {α : Type*} {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) :
    σ * (σ * τ) * σ⁻¹ = (σ * τ)⁻¹ := by
  rw [isFPFInv_inv hσ, mul_inv_rev, isFPFInv_inv hσ, isFPFInv_inv hτ]
  have h1 : σ * (σ * τ) * σ = (σ * σ) * τ * σ := by group
  rw [h1, hσ.1, one_mul]

private lemma sigma_zpow_apply {α : Type*} {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) (n : ℤ) (x : α) :
    σ (((σ * τ) ^ n) x) = ((σ * τ) ^ (-n)) (σ x) := by
  have hconj : σ * (σ * τ) ^ n * σ⁻¹ = (σ * τ) ^ (-n) := by
    rw [← conj_zpow, sigma_conj_prod hσ hτ, inv_zpow, zpow_neg]
  have hx := Equiv.Perm.ext_iff.mp hconj (σ x)
  simp only [Equiv.Perm.mul_apply, isFPFInv_inv hσ, isFPFInv_apply_apply hσ] at hx
  exact hx

private lemma not_sameCycle_sigma {α : Type*} {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) (x : α) :
    ¬ (σ * τ).SameCycle x (σ x) := by
  rintro ⟨n, hn⟩
  rcases Int.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hnq : n = q + q := hq
    let w := ((σ * τ) ^ q) x
    have hw : σ w = w := by
      dsimp only [w]
      rw [sigma_zpow_apply hσ hτ q x, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, hnq]
      have hexp : -q + (q + q) = q := by ring
      rw [hexp]
    exact hσ.2 w hw
  · let w := ((σ * τ) ^ q) x
    have hw : σ w = (σ * τ) w := by
      dsimp only [w]
      rw [sigma_zpow_apply hσ hτ q x, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, hq]
      have hexp : -q + (2 * q + 1) = 1 + q := by ring
      rw [hexp, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    have htw : τ w = w := σ.injective (by simpa [Equiv.Perm.mul_apply] using hw.symm)
    exact hτ.2 w htw

private lemma orbit_image_sigma {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) (x : α) :
    (orbit (σ * τ) x).image σ = orbit (σ * τ) (σ x) := by
  ext y
  simp only [Finset.mem_image, mem_orbit]
  constructor
  · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
    exact ⟨-n, (sigma_zpow_apply hσ hτ n x).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨((σ * τ) ^ (-n)) x, ⟨-n, rfl⟩, ?_⟩
    rw [sigma_zpow_apply hσ hτ (-n) x, neg_neg]

private lemma orbit_disjoint_sigma {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) (x : α) :
    Disjoint (orbit (σ * τ) x) (orbit (σ * τ) (σ x)) :=
  orbit_disjoint_of_not_sameCycle (not_sameCycle_sigma hσ hτ x)

private lemma orbit_card_sigma {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) (x : α) :
    (orbit (σ * τ) (σ x)).card = (orbit (σ * τ) x).card := by
  rw [← orbit_image_sigma hσ hτ x, Finset.card_image_of_injective _ σ.injective]

private lemma cycleFactor_support_eq_orbit {α : Type*} [Fintype α] [DecidableEq α]
    {π c : Equiv.Perm α} (hc : c ∈ π.cycleFactorsFinset) {x : α} (hx : x ∈ c.support) :
    c.support = orbit π x := by
  obtain ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  have hpow_eq : ∀ n : ℕ, (c ^ n) x ∈ c.support ∧ (c ^ n) x = (π ^ n) x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hmem : c ((c ^ n) x) ∈ c.support := by
        rw [Equiv.Perm.mem_support]
        intro hfix
        exact (Equiv.Perm.mem_support.mp ih.1) (c.injective hfix)
      refine ⟨by simpa [pow_succ', Equiv.Perm.mul_apply] using hmem, ?_⟩
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hagree _ ih.1, ih.2]
  ext y
  rw [mem_orbit]
  constructor
  · intro hy
    have hsc : c.SameCycle x y := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
    obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc
    exact ⟨(n : ℤ), by rw [zpow_natCast, ← (hpow_eq n).2]⟩
  · intro hsc
    obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc
    rw [← (hpow_eq n).2]
    exact (hpow_eq n).1

private lemma mem_cycleType_iff_orbit {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {m : ℕ} (hm : 2 ≤ m) :
    m ∈ π.cycleType ↔ ∃ x : α, (orbit π x).card = m := by
  rw [Equiv.Perm.cycleType_def, Multiset.mem_map]
  constructor
  · rintro ⟨c, hc, hcard⟩
    simp only [Function.comp_apply] at hcard
    have hc' : c ∈ π.cycleFactorsFinset := hc
    have hne : c.support.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, by rw [← cycleFactor_support_eq_orbit hc' hx, hcard]⟩
  · rintro ⟨x, hcard⟩
    have hxπ : x ∈ π.support := by
      rw [Equiv.Perm.mem_support]
      intro hfix
      have hsub : orbit π x = {x} := by
        ext y
        simp only [mem_orbit, Finset.mem_singleton]
        exact ⟨fun h => (h.eq_of_left hfix).symm, fun h => h ▸ Equiv.Perm.SameCycle.refl π x⟩
      rw [hsub, Finset.card_singleton] at hcard
      omega
    have hc : π.cycleOf x ∈ π.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxπ
    have hxc : x ∈ (π.cycleOf x).support := by
      rw [Equiv.Perm.mem_support, (Equiv.Perm.SameCycle.refl π x).cycleOf_apply]
      exact Equiv.Perm.mem_support.mp hxπ
    exact ⟨π.cycleOf x, hc, by simp only [Function.comp_apply]; rw [cycleFactor_support_eq_orbit hc hxc, hcard]⟩

private lemma max_sup_cycleType_le {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {B : ℕ} (hB : 1 ≤ B) (h : ∀ x : α, (orbit π x).card ≤ B) :
    max π.cycleType.sup 1 ≤ B := by
  rw [max_le_iff]
  refine ⟨?_, hB⟩
  rw [Multiset.sup_le]
  intro m hm
  have hm2 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
  obtain ⟨x, rfl⟩ := (mem_cycleType_iff_orbit hm2).mp hm
  exact h x

private lemma orbit_card_le_max_sup_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) :
    (orbit π x).card ≤ max π.cycleType.sup 1 := by
  by_cases h1 : (orbit π x).card ≤ 1
  · exact le_trans h1 (le_max_right _ _)
  · have hm : (orbit π x).card ∈ π.cycleType :=
      (mem_cycleType_iff_orbit (by omega)).mpr ⟨x, rfl⟩
    exact le_trans (Multiset.le_sup hm) (le_max_left _ _)

private lemma orbit_subset_of_invariant {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α}
    {S : Finset α} (hSσ : ∀ x ∈ S, σ x ∈ S) (hSτ : ∀ x ∈ S, τ x ∈ S)
    {x : α} (hx : x ∈ S) :
    orbit (σ * τ) x ⊆ S := by
  intro y hy
  obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow (mem_orbit.mp hy)
  clear hy
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact hSσ _ (hSτ _ ih)

private lemma multiset_sup_mem {s : Multiset ℕ} (hs : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; simp
    · rw [Multiset.sup_cons, Multiset.mem_cons]
      rcases le_total a t.sup with hle | hle
      · right; rw [sup_eq_right.mpr hle]; exact ih ht
      · left; exact sup_eq_left.mpr hle

private lemma part1_vanishing (t k : ℕ) (ht : 3 ≤ t) (hk : 2 * t ≤ k)
    (σ τ : Equiv.Perm (Fin (2 * k))) (hσ : IsPerfectMatching σ) (hτ : IsPerfectMatching τ)
    (hint : SetwiseIntersecting t σ τ) :
    (∑ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s,
      if k - max ((σ * τ).cycleType.sup) 1 = r then
        (2 * ((k : ℝ) - 2 * s + 1) /
          ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))
      else 0) = 0 := by
  obtain ⟨S, hScard, hSσ, hSτ⟩ := hint
  have hσ' : IsFPFInv σ := hσ
  have hτ' : IsFPFInv τ := hτ
  have hSc_σ : ∀ x ∈ Sᶜ, σ x ∈ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl] at hx ⊢
    intro hmem
    have := hSσ (σ x) hmem
    rw [isFPFInv_apply_apply hσ'] at this
    exact hx this
  have hSc_τ : ∀ x ∈ Sᶜ, τ x ∈ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl] at hx ⊢
    intro hmem
    have := hSτ (τ x) hmem
    rw [isFPFInv_apply_apply hτ'] at this
    exact hx this
  have horb_le : ∀ x : Fin (2 * k), (orbit (σ * τ) x).card ≤ k - t := by
    intro x
    have hdisj := orbit_disjoint_sigma hσ' hτ' x
    have hcard_eq := orbit_card_sigma hσ' hτ' x
    by_cases hxS : x ∈ S
    · have hsub1 : orbit (σ * τ) x ⊆ S := orbit_subset_of_invariant hSσ hSτ hxS
      have hsub2 : orbit (σ * τ) (σ x) ⊆ S :=
        orbit_subset_of_invariant hSσ hSτ (hSσ x hxS)
      have hunion := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      rw [Finset.card_union_of_disjoint hdisj, hcard_eq, hScard] at hunion
      omega
    · have hxSc : x ∈ Sᶜ := Finset.mem_compl.mpr hxS
      have hsub1 : orbit (σ * τ) x ⊆ Sᶜ := orbit_subset_of_invariant hSc_σ hSc_τ hxSc
      have hsub2 : orbit (σ * τ) (σ x) ⊆ Sᶜ :=
        orbit_subset_of_invariant hSc_σ hSc_τ (hSc_σ x hxSc)
      have hunion := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_compl, Fintype.card_fin,
        hScard] at hunion
      omega
  have hsup : max ((σ * τ).cycleType.sup) 1 ≤ k - t :=
    max_sup_cycleType_le (by omega) horb_le
  refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_Icc] at hs
  rw [Finset.mem_range] at hr
  rw [if_neg (by omega)]

/-! ### Section 2: Canonical involution `flip` and single alternating cycle count -/

private def flip (m : ℕ) : Equiv.Perm (Fin m × Fin 2) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 + 1)
  left_inv p := by rcases p with ⟨i, b⟩; fin_cases b <;> rfl
  right_inv p := by rcases p with ⟨i, b⟩; fin_cases b <;> rfl

private lemma flip_isFPFInv (m : ℕ) : IsFPFInv (flip m) := by
  refine ⟨Equiv.ext fun p => ?_, fun p => ?_⟩
  · rcases p with ⟨i, b⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    fin_cases b <;> simp [flip]
  · rcases p with ⟨i, b⟩
    intro h
    have hb : b + 1 = b := congrArg Prod.snd h
    fin_cases b <;> simp at hb

private lemma exists_conj_flip :
    ∀ (k : ℕ) (α : Type) [Fintype α] [DecidableEq α] (σ : Equiv.Perm α),
      Fintype.card α = 2 * k → IsFPFInv σ →
      ∃ e : α ≃ Fin k × Fin 2, ∀ x, e (σ x) = flip k (e x)
  | 0, α, _, _, σ, hcard, _ => by
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty α (Fin 0 × Fin 2), fun x => hempty.false x |>.elim⟩
  | k + 1, α, _, _, σ, hcard, hσ => by
    obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let b := σ a
    have hba : b ≠ a := hσ.2 a
    have hab : a ≠ b := hba.symm
    have hσb : σ b = a := isFPFInv_apply_apply hσ a
    let S : Finset α := (Finset.univ.erase a).erase b
    have hS_mem : ∀ x : α, x ∈ S ↔ x ≠ b ∧ x ≠ a := fun x => by
      simp [S]
    have hS_card : Fintype.card ↥S = 2 * k := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
      omega
    have hσS : ∀ u : ↥S, σ u.1 ∈ S := fun u => by
      obtain ⟨hub, hua⟩ := (hS_mem u.1).mp u.2
      refine (hS_mem (σ u.1)).mpr ⟨?_, ?_⟩
      · intro h; exact hua (σ.injective (by rw [h]))
      · intro h; exact hub (σ.injective (by rw [h, hσb]))
    let σ' : Equiv.Perm ↥S :=
      ⟨fun u => ⟨σ u.1, hσS u⟩, fun u => ⟨σ u.1, hσS u⟩,
        fun u => Subtype.ext (isFPFInv_apply_apply hσ u.1),
        fun u => Subtype.ext (isFPFInv_apply_apply hσ u.1)⟩
    have hσ'_fpf : IsFPFInv σ' :=
      ⟨Equiv.ext fun u => Subtype.ext (isFPFInv_apply_apply hσ u.1),
        fun u h => hσ.2 u.1 (congrArg Subtype.val h)⟩
    obtain ⟨e', he'⟩ := exists_conj_flip k ↥S σ' hS_card hσ'_fpf
    let toF : α → Fin (k + 1) × Fin 2 := fun x =>
      if hxa : x = a then (Fin.last k, 0)
      else if hxb : x = b then (Fin.last k, 1)
      else let p := e' ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩; (p.1.castSucc, p.2)
    let invF : Fin (k + 1) × Fin 2 → α := fun p =>
      if hp : p.1 = Fin.last k then (if p.2 = 0 then a else b)
      else (e'.symm (p.1.castPred hp, p.2)).1
    have hleft : ∀ x, invF (toF x) = x := fun x => by
      dsimp only [toF, invF]
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxb : x = b
        · subst hxb; simp [hba]
        · rw [dif_neg hxa, dif_neg hxb]
          have hne : (e' ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩).1.castSucc ≠ Fin.last k :=
            Fin.castSucc_ne_last _
          rw [dif_neg hne]
          have hcp : (e' ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩).1.castSucc.castPred hne =
              (e' ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩).1 := Fin.castPred_castSucc _
          rw [hcp]
          simp
    have hright : ∀ p, toF (invF p) = p := fun p => by
      rcases p with ⟨i, c⟩
      dsimp only [toF, invF]
      by_cases hi : i = Fin.last k
      · subst hi
        rw [dif_pos rfl]
        fin_cases c
        · simp
        · simp [hba]
      · rw [dif_neg hi]
        set u := e'.symm (i.castPred hi, c)
        obtain ⟨hub, hua⟩ := (hS_mem u.1).mp u.2
        rw [dif_neg hua, dif_neg hub]
        have hu : (⟨u.1, (hS_mem u.1).mpr ⟨hub, hua⟩⟩ : ↥S) = u := Subtype.ext rfl
        rw [hu, Equiv.apply_symm_apply]
        exact Prod.ext (Fin.castSucc_castPred i hi) rfl
    refine ⟨⟨toF, invF, hleft, hright⟩, fun x => ?_⟩
    change toF (σ x) = flip (k + 1) (toF x)
    dsimp only [toF, flip]
    by_cases hxa : x = a
    · subst hxa; rw [dif_pos rfl, dif_neg hba, dif_pos rfl]; rfl
    · by_cases hxb : x = b
      · subst hxb; rw [hσb, dif_pos rfl, dif_neg hba, dif_pos rfl]; rfl
      · have hσxS := hσS ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩
        obtain ⟨hσb', hσa'⟩ := (hS_mem (σ x)).mp hσxS
        rw [dif_neg hσa', dif_neg hσb', dif_neg hxa, dif_neg hxb]
        have heq : e' ⟨σ x, (hS_mem (σ x)).mpr ⟨hσb', hσa'⟩⟩ =
            ((e' ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩).1, (e' ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩).2 + 1) :=
          he' ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩
        rw [heq]
        rfl

private def SingleAltCycle (m : ℕ) : Finset (Equiv.Perm (Fin m × Fin 2)) :=
  Finset.univ.filter fun τ =>
    IsFPFInv τ ∧ ∀ x : Fin m × Fin 2, (orbit (flip m * τ) x).card = m

private lemma up_pair_ne_last {m : ℕ} (x : Fin m × Fin 2) (c : Fin 2) :
    (x.1.castSucc, x.2) ≠ (Fin.last m, c) := fun h =>
  Fin.castSucc_ne_last x.1 (congrArg Prod.fst h)

private lemma singleAltCycle_one : (SingleAltCycle 1).card = 1 := by
  have heq : SingleAltCycle 1 = {flip 1} := by
    ext τ
    simp only [SingleAltCycle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hτ, _⟩
      apply Equiv.ext
      rintro ⟨i, b⟩
      fin_cases i
      fin_cases b
      · have h0 := hτ.2 (0, 0)
        rcases hval : τ (0, 0) with ⟨j, c⟩
        fin_cases j; fin_cases c
        · exact absurd hval h0
        · exact hval
      · have h1 := hτ.2 (0, 1)
        rcases hval : τ (0, 1) with ⟨j, c⟩
        fin_cases j; fin_cases c
        · exact hval
        · exact absurd hval h1
    · rintro rfl
      refine ⟨flip_isFPFInv 1, fun x => ?_⟩
      rw [(flip_isFPFInv 1).1]
      have horb : orbit (1 : Equiv.Perm (Fin 1 × Fin 2)) x = {x} := by
        ext y; simp [mem_orbit, Equiv.Perm.sameCycle_one, eq_comm]
      rw [horb, Finset.card_singleton]
  rw [heq, Finset.card_singleton]

/-- Contraction bijection for counting single alternating `2(m+1)`-cycles (`m ≥ 1`). -/
private lemma card_singleAltCycle_succ (m : ℕ) (hm : 1 ≤ m) :
    (SingleAltCycle (m + 1)).card = (2 * m) * (SingleAltCycle m).card := by
  let up : Fin m × Fin 2 ↪ Fin (m + 1) × Fin 2 :=
    ⟨fun p => (p.1.castSucc, p.2), fun ⟨i, b⟩ ⟨j, c⟩ h => by
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2⟩
  let L0 : Fin (m + 1) × Fin 2 := (Fin.last m, 0)
  let L1 : Fin (m + 1) × Fin 2 := (Fin.last m, 1)
  have hupL0 : ∀ x : Fin m × Fin 2, up x ≠ L0 := fun x => up_pair_ne_last x 0
  have hupL1 : ∀ x : Fin m × Fin 2, up x ≠ L1 := fun x => up_pair_ne_last x 1
  have hL01 : L0 ≠ L1 := fun h => by
    have hs : (0 : Fin 2) = 1 := congrArg Prod.snd h
    exact absurd hs (by decide)
  have hL10 : L1 ≠ L0 := hL01.symm
  have hflipL0 : flip (m + 1) L0 = L1 := rfl
  have hflipL1 : flip (m + 1) L1 = L0 := rfl
  have hflipUp : ∀ x : Fin m × Fin 2, flip (m + 1) (up x) = up (flip m x) := fun _ => rfl
  have h_sameCycle_iff :
      ∀ (τ : Equiv.Perm (Fin (m + 1) × Fin 2)) (τ' : Equiv.Perm (Fin m × Fin 2))
        (a' b' : Fin m × Fin 2),
        (∀ x, x ≠ a' → x ≠ b' → (flip (m + 1) * τ) (up x) = up ((flip m * τ') x)) →
        (flip (m + 1) * τ) (up a') = L1 →
        (flip (m + 1) * τ) L1 = up ((flip m * τ') a') →
        (flip (m + 1) * τ) (up b') = L0 →
        (flip (m + 1) * τ) L0 = up ((flip m * τ') b') →
        ∀ x y : Fin m × Fin 2,
          (flip (m + 1) * τ).SameCycle (up x) (up y) ↔ (flip m * τ').SameCycle x y := by
    intro τ τ' a' b' hother ha1 ha2 hb1 hb2 x y
    let π := flip (m + 1) * τ
    let π' := flip m * τ'
    have hstep : ∀ z : Fin m × Fin 2, π.SameCycle (up z) (up (π' z)) := fun z => by
      by_cases hza : z = a'
      · subst hza
        rw [← Equiv.Perm.sameCycle_apply_left (f := π), show π (up z) = L1 from ha1,
          ← Equiv.Perm.sameCycle_apply_left (f := π), show π L1 = up (π' z) from ha2]
      · by_cases hzb : z = b'
        · subst hzb
          rw [← Equiv.Perm.sameCycle_apply_left (f := π), show π (up z) = L0 from hb1,
            ← Equiv.Perm.sameCycle_apply_left (f := π), show π L0 = up (π' z) from hb2]
        · rw [← Equiv.Perm.sameCycle_apply_left (f := π), hother z hza hzb]
    constructor
    · intro hsc
      obtain ⟨n, hn⟩ := sameCycle_exists_nat_pow hsc
      clear hsc
      induction n using Nat.strong_induction_on generalizing x with
      | h n ih =>
        cases n with
        | zero =>
          simp only [pow_zero, Equiv.Perm.one_apply] at hn
          rw [up.injective hn]
        | succ n' =>
          rw [pow_succ, Equiv.Perm.mul_apply] at hn
          by_cases hxa : x = a'
          · subst hxa
            change (π ^ n') (π (up x)) = up y at hn
            rw [show π (up x) = L1 from ha1] at hn
            cases n' with
            | zero =>
              simp only [pow_zero, Equiv.Perm.one_apply] at hn
              exact absurd hn.symm (up_pair_ne_last y 1)
            | succ n'' =>
              rw [pow_succ, Equiv.Perm.mul_apply, show π L1 = up (π' x) from ha2] at hn
              exact (Equiv.Perm.sameCycle_apply_left (f := π')).mp
                (ih n'' (by omega) (π' x) hn)
          · by_cases hxb : x = b'
            · subst hxb
              change (π ^ n') (π (up x)) = up y at hn
              rw [show π (up x) = L0 from hb1] at hn
              cases n' with
              | zero =>
                simp only [pow_zero, Equiv.Perm.one_apply] at hn
                exact absurd hn.symm (up_pair_ne_last y 0)
              | succ n'' =>
                rw [pow_succ, Equiv.Perm.mul_apply, show π L0 = up (π' x) from hb2] at hn
                exact (Equiv.Perm.sameCycle_apply_left (f := π')).mp
                  (ih n'' (by omega) (π' x) hn)
            · change (π ^ n') (π (up x)) = up y at hn
              rw [hother x hxa hxb] at hn
              exact (Equiv.Perm.sameCycle_apply_left (f := π')).mp
                (ih n' (by omega) (π' x) hn)
    · intro hsc
      obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc
      clear hsc
      induction n with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (hstep _)
  -- Forward existence spec for surjectivity of mkInv
  have h_fwd_spec : ∀ τ ∈ SingleAltCycle (m + 1),
      ∃ (a' : Fin m × Fin 2) (τ' : Equiv.Perm (Fin m × Fin 2)),
        up a' = τ L0 ∧
        τ' ∈ SingleAltCycle m ∧
        (∀ x : Fin m × Fin 2,
          up (τ' x) = if x = a' then τ L1 else if up x = τ L1 then up a' else τ (up x)) := by
    intro τ hτ
    obtain ⟨hτfpf, hτorb⟩ := (Finset.mem_filter.mp hτ).2
    have hτL0_ne0 : τ L0 ≠ L0 := hτfpf.2 L0
    have hτL0_ne1 : τ L0 ≠ L1 := by
      intro h
      have hfix : (flip (m + 1) * τ) L0 = L0 := by
        rw [Equiv.Perm.mul_apply, h, hflipL1]
      have horb1 : orbit (flip (m + 1) * τ) L0 = {L0} := by
        ext y; simp only [mem_orbit, Finset.mem_singleton]
        exact ⟨fun hsc => (hsc.eq_of_left hfix).symm, fun hy => hy ▸ Equiv.Perm.SameCycle.refl _ _⟩
      have hc := hτorb L0
      rw [horb1, Finset.card_singleton] at hc
      omega
    have hτL1_ne1 : τ L1 ≠ L1 := hτfpf.2 L1
    have hτL1_ne0 : τ L1 ≠ L0 := fun h => hτL0_ne1 (by rw [← h, isFPFInv_apply_apply hτfpf])
    have ha_ne_last : (τ L0).1 ≠ Fin.last m := by
      intro h
      rcases heq : τ L0 with ⟨i, c⟩
      rw [heq] at h; dsimp at h; subst h
      fin_cases c
      · exact hτL0_ne0 heq
      · exact hτL0_ne1 heq
    have hb_ne_last : (τ L1).1 ≠ Fin.last m := by
      intro h
      rcases heq : τ L1 with ⟨i, c⟩
      rw [heq] at h; dsimp at h; subst h
      fin_cases c
      · exact hτL1_ne0 heq
      · exact hτL1_ne1 heq
    let a' : Fin m × Fin 2 := ((τ L0).1.castPred ha_ne_last, (τ L0).2)
    let b' : Fin m × Fin 2 := ((τ L1).1.castPred hb_ne_last, (τ L1).2)
    have hua : up a' = τ L0 := Prod.ext (Fin.castSucc_castPred _ ha_ne_last) rfl
    have hub : up b' = τ L1 := Prod.ext (Fin.castSucc_castPred _ hb_ne_last) rfl
    have hab' : a' ≠ b' := fun h => hL01 (τ.injective (hua.symm.trans ((congrArg up h).trans hub)))
    have hτup_ne_last : ∀ x : Fin m × Fin 2, x ≠ a' → x ≠ b' → (τ (up x)).1 ≠ Fin.last m := by
      intro x hxa hxb hlast
      rcases heq : τ (up x) with ⟨i, c⟩
      rw [heq] at hlast; dsimp at hlast; subst hlast
      fin_cases c
      · have hτx : τ (up x) = L0 := heq
        exact hxa (up.injective (by rw [hua, ← hτx, isFPFInv_apply_apply hτfpf]))
      · have hτx : τ (up x) = L1 := heq
        exact hxb (up.injective (by rw [hub, ← hτx, isFPFInv_apply_apply hτfpf]))
    let g : Fin m × Fin 2 → Fin m × Fin 2 := fun x =>
      if hxa : x = a' then b'
      else if hxb : x = b' then a'
      else ((τ (up x)).1.castPred (hτup_ne_last x hxa hxb), (τ (up x)).2)
    have hup_g : ∀ x, up (g x) = if x = a' then τ L1 else if x = b' then τ L0 else τ (up x) := by
      intro x
      dsimp only [g]
      by_cases hxa : x = a'
      · rw [dif_pos hxa, if_pos hxa, hub]
      · by_cases hxb : x = b'
        · rw [dif_neg hxa, dif_pos hxb, if_neg hxa, if_pos hxb, hua]
        · rw [dif_neg hxa, dif_neg hxb, if_neg hxa, if_neg hxb]
          exact Prod.ext (Fin.castSucc_castPred _ (hτup_ne_last x hxa hxb)) rfl
    have hga : g a' = b' := by dsimp only [g]; rw [dif_pos rfl]
    have hgb : g b' = a' := by dsimp only [g]; rw [dif_neg hab'.symm, dif_pos rfl]
    have hg_inv : ∀ x, g (g x) = x := fun x => by
      by_cases hxa : x = a'
      · subst hxa; rw [hga, hgb]
      · by_cases hxb : x = b'
        · subst hxb; rw [hgb, hga]
        · apply up.injective
          have hgx_a' : g x ≠ a' := fun h => by
            have h1 := (hup_g x).symm.trans (congrArg up h)
            rw [if_neg hxa, if_neg hxb, hua] at h1
            exact up_pair_ne_last x 0 (τ.injective h1)
          have hgx_b' : g x ≠ b' := fun h => by
            have h1 := (hup_g x).symm.trans (congrArg up h)
            rw [if_neg hxa, if_neg hxb, hub] at h1
            exact up_pair_ne_last x 1 (τ.injective h1)
          rw [hup_g (g x), if_neg hgx_a', if_neg hgx_b', hup_g x, if_neg hxa, if_neg hxb,
            isFPFInv_apply_apply hτfpf]
    let τ' : Equiv.Perm (Fin m × Fin 2) := ⟨g, g, hg_inv, hg_inv⟩
    have hτ'_fpf : IsFPFInv τ' := by
      refine ⟨Equiv.ext hg_inv, fun x h => ?_⟩
      have hup := congrArg up h
      change up (g x) = up x at hup
      rw [hup_g x] at hup
      by_cases hxa : x = a'
      · subst hxa; rw [if_pos rfl] at hup; exact hab' (up.injective (by rw [← hup, hub]))
      · by_cases hxb : x = b'
        · subst hxb; rw [if_neg hxa, if_pos rfl] at hup
          exact hab' (up.injective (by rw [hua, hup]))
        · rw [if_neg hxa, if_neg hxb] at hup; exact hτfpf.2 (up x) hup
    have hsc_iff := h_sameCycle_iff τ τ' a' b'
      (fun x hxa hxb => by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hflipUp]
        congr 1
        change τ (up x) = up (g x)
        rw [hup_g x, if_neg hxa, if_neg hxb])
      (by
        rw [Equiv.Perm.mul_apply, hua, isFPFInv_apply_apply hτfpf, hflipL0])
      (by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hflipUp]
        congr 1
        change τ L1 = up (g a')
        rw [hup_g a', if_pos rfl])
      (by
        rw [Equiv.Perm.mul_apply, hub, isFPFInv_apply_apply hτfpf, hflipL1])
      (by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hflipUp]
        congr 1
        change τ L0 = up (g b')
        rw [hup_g b', if_neg hab'.symm, if_pos rfl])
    have hτ'_orb : ∀ x : Fin m × Fin 2, (orbit (flip m * τ') x).card = m := by
      intro x
      have hL_not_same : ¬ (flip (m + 1) * τ).SameCycle L0 L1 :=
        not_sameCycle_sigma (flip_isFPFInv (m + 1)) hτfpf L0
      have hunion_all : orbit (flip (m + 1) * τ) L0 ∪ orbit (flip (m + 1) * τ) L1 = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint (orbit_disjoint_of_not_sameCycle hL_not_same),
          hτorb L0, hτorb L1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        omega
      have hx_in : up x ∈ orbit (flip (m + 1) * τ) L0 ∨ up x ∈ orbit (flip (m + 1) * τ) L1 := by
        have := Finset.mem_univ (up x)
        rw [← hunion_all, Finset.mem_union] at this
        exact this
      have hcard_map :
          (((orbit (flip (m + 1) * τ) (up x)).erase L0).erase L1).card =
            (orbit (flip m * τ') x).card := by
        have heq : ((orbit (flip (m + 1) * τ) (up x)).erase L0).erase L1 =
            (orbit (flip m * τ') x).map up := by
          ext z
          simp only [Finset.mem_erase, mem_orbit, Finset.mem_map]
          constructor
          · rintro ⟨hz1, hz0, hsc⟩
            have hz_ne : z.1 ≠ Fin.last m := by
              intro h; rcases z with ⟨i, c⟩; dsimp at h; subst h
              fin_cases c
              · exact hz0 rfl
              · exact hz1 rfl
            let z' : Fin m × Fin 2 := (z.1.castPred hz_ne, z.2)
            have huz : up z' = z := Prod.ext (Fin.castSucc_castPred _ hz_ne) rfl
            exact ⟨z', (hsc_iff x z').mp (huz.symm ▸ hsc), huz⟩
          · rintro ⟨z', hsc', rfl⟩
            exact ⟨up_pair_ne_last z' 1, up_pair_ne_last z' 0, (hsc_iff x z').mpr hsc'⟩
        rw [heq, Finset.card_map]
      rcases hx_in with h0 | h1
      · have h0' : L0 ∈ orbit (flip (m + 1) * τ) (up x) :=
          mem_orbit.mpr (mem_orbit.mp h0).symm
        have h1' : L1 ∉ orbit (flip (m + 1) * τ) (up x) := fun hmem =>
          hL_not_same ((mem_orbit.mp h0').symm.trans (mem_orbit.mp hmem))
        rw [Finset.erase_eq_of_notMem (fun h => h1' (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem h0', hτorb (up x)] at hcard_map
        omega
      · have h1' : L1 ∈ orbit (flip (m + 1) * τ) (up x) :=
          mem_orbit.mpr (mem_orbit.mp h1).symm
        have h0' : L0 ∉ orbit (flip (m + 1) * τ) (up x) := fun hmem =>
          hL_not_same ((mem_orbit.mp hmem).symm.trans (mem_orbit.mp h1'))
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hL10, h1'⟩),
          Finset.erase_eq_of_notMem h0', hτorb (up x)] at hcard_map
        omega
    refine ⟨a', τ', hua, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ'_fpf, hτ'_orb⟩, fun x => ?_⟩
    change up (g x) = _
    rw [hup_g x]
    by_cases hxa : x = a'
    · rw [if_pos hxa, if_pos hxa]
    · rw [if_neg hxa, if_neg hxa]
      by_cases hxb : x = b'
      · subst hxb; rw [if_pos rfl, if_pos hub, hua]
      · rw [if_neg hxb, if_neg (fun h => hxb (up.injective (h.trans hub.symm)))]
  -- Backward map: (Fin m × Fin 2) × SingleAltCycle m → SingleAltCycle (m + 1)
  let mkInv : (Fin m × Fin 2) × {τ' : Equiv.Perm (Fin m × Fin 2) // τ' ∈ SingleAltCycle m} →
      {τ : Equiv.Perm (Fin (m + 1) × Fin 2) // τ ∈ SingleAltCycle (m + 1)} := fun ⟨a', ⟨τ', hτ'⟩⟩ => by
    have hτ'_spec := (Finset.mem_filter.mp hτ').2
    let b' := τ' a'
    have hab' : a' ≠ b' := (hτ'_spec.1.2 a').symm
    have hba' : b' ≠ a' := hab'.symm
    have hτ'b : τ' b' = a' := isFPFInv_apply_apply hτ'_spec.1 a'
    let f : Fin (m + 1) × Fin 2 → Fin (m + 1) × Fin 2 := fun z =>
      if hz0 : z = L0 then up a'
      else if hz1 : z = L1 then up b'
      else if z = up a' then L0
      else if z = up b' then L1
      else
        let hne : z.1 ≠ Fin.last m := fun h => by
          rcases z with ⟨i, c⟩; dsimp at h; subst h
          fin_cases c
          · exact hz0 rfl
          · exact hz1 rfl
        up (τ' (z.1.castPred hne, z.2))
    have hf_up : ∀ x : Fin m × Fin 2,
        f (up x) = if x = a' then L0 else if x = b' then L1 else up (τ' x) := fun x => by
      dsimp only [f]
      rw [dif_neg (hupL0 x), dif_neg (hupL1 x)]
      by_cases hxa : x = a'
      · subst hxa; simp
      · by_cases hxb : x = b'
        · rw [if_neg (up.injective.ne hxa), if_pos (congrArg up hxb), if_neg hxa, if_pos hxb]
        · rw [if_neg (up.injective.ne hxa), if_neg (up.injective.ne hxb),
            if_neg hxa, if_neg hxb]
          congr 2
    have hf_L0 : f L0 = up a' := by dsimp only [f]; rw [dif_pos rfl]
    have hf_L1 : f L1 = up b' := by dsimp only [f]; rw [dif_neg hL10, dif_pos rfl]
    have hf_inv : ∀ z, f (f z) = z := fun z => by
      by_cases hz0 : z = L0
      · subst hz0; rw [hf_L0, hf_up, if_pos rfl]
      · by_cases hz1 : z = L1
        · subst hz1; rw [hf_L1, hf_up, if_neg hba', if_pos rfl]
        · have hne : z.1 ≠ Fin.last m := fun h => by
            rcases z with ⟨i, c⟩; dsimp at h; subst h
            fin_cases c
            · exact hz0 rfl
            · exact hz1 rfl
          let x : Fin m × Fin 2 := (z.1.castPred hne, z.2)
          have hux : up x = z := Prod.ext (Fin.castSucc_castPred _ hne) rfl
          rw [← hux, hf_up]
          by_cases hxa : x = a'
          · rw [if_pos hxa, hf_L0, ← hxa]
          · by_cases hxb : x = b'
            · rw [if_neg hxa, if_pos hxb, hf_L1, ← hxb]
            · rw [if_neg hxa, if_neg hxb, hf_up]
              have hτx_ne_a : τ' x ≠ a' := fun h => hxb (by
                rw [← isFPFInv_apply_apply hτ'_spec.1 x, h])
              have hτx_ne_b : τ' x ≠ b' := fun h => hxa (by
                rw [← isFPFInv_apply_apply hτ'_spec.1 x, h, hτ'b])
              rw [if_neg hτx_ne_a, if_neg hτx_ne_b, isFPFInv_apply_apply hτ'_spec.1]
    let τ : Equiv.Perm (Fin (m + 1) × Fin 2) := ⟨f, f, hf_inv, hf_inv⟩
    have hτ_fpf : IsFPFInv τ := by
      refine ⟨Equiv.ext hf_inv, fun z => ?_⟩
      change f z ≠ z
      by_cases hz0 : z = L0
      · subst hz0; rw [hf_L0]; exact up_pair_ne_last a' 0
      · by_cases hz1 : z = L1
        · subst hz1; rw [hf_L1]; exact up_pair_ne_last b' 1
        · have hne : z.1 ≠ Fin.last m := fun h => by
            rcases z with ⟨i, c⟩; dsimp at h; subst h
            fin_cases c
            · exact hz0 rfl
            · exact hz1 rfl
          let x : Fin m × Fin 2 := (z.1.castPred hne, z.2)
          have hux : up x = z := Prod.ext (Fin.castSucc_castPred _ hne) rfl
          rw [← hux, hf_up]
          by_cases hxa : x = a'
          · rw [if_pos hxa]; exact (up_pair_ne_last x 0).symm
          · by_cases hxb : x = b'
            · rw [if_neg hxa, if_pos hxb]; exact (up_pair_ne_last x 1).symm
            · rw [if_neg hxa, if_neg hxb]; exact up.injective.ne (hτ'_spec.1.2 x)
    have hsc_iff := h_sameCycle_iff τ τ' a' b'
      (fun x hxa hxb => by
        change flip (m + 1) (f (up x)) = up (flip m (τ' x))
        rw [hf_up, if_neg hxa, if_neg hxb, hflipUp])
      (by change flip (m + 1) (f (up a')) = L1; rw [hf_up, if_pos rfl, hflipL0])
      (by change flip (m + 1) (f L1) = up (flip m (τ' a')); rw [hf_L1, hflipUp])
      (by change flip (m + 1) (f (up b')) = L0; rw [hf_up, if_neg hba', if_pos rfl, hflipL1])
      (by change flip (m + 1) (f L0) = up (flip m (τ' b')); rw [hf_L0, hτ'b, hflipUp])
    have hab_not_same : ¬ (flip m * τ').SameCycle a' b' := by
      intro h
      have hflip : (flip m * τ').SameCycle a' (flip m b') := by
        refine ⟨1, ?_⟩; simp [b']
      exact not_sameCycle_sigma (flip_isFPFInv m) hτ'_spec.1 b' (h.symm.trans hflip)
    have hunion_m : orbit (flip m * τ') a' ∪ orbit (flip m * τ') b' = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint (orbit_disjoint_of_not_sameCycle hab_not_same),
        hτ'_spec.2 a', hτ'_spec.2 b', Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    have horb_up : ∀ x : Fin m × Fin 2, (orbit (flip (m + 1) * τ) (up x)).card = m + 1 := by
      intro x
      have hx_in : x ∈ orbit (flip m * τ') a' ∨ x ∈ orbit (flip m * τ') b' := by
        have := Finset.mem_univ x; rw [← hunion_m, Finset.mem_union] at this; exact this
      have hL1_eq : (flip (m + 1) * τ) (up a') = L1 := by
        change flip (m + 1) (f (up a')) = L1; rw [hf_up, if_pos rfl, hflipL0]
      have hL0_eq : (flip (m + 1) * τ) (up b') = L0 := by
        change flip (m + 1) (f (up b')) = L0; rw [hf_up, if_neg hba', if_pos rfl, hflipL1]
      rcases hx_in with ha | hb
      · have hset : orbit (flip (m + 1) * τ) (up x) = insert L1 ((orbit (flip m * τ') x).map up) := by
          ext z
          simp only [mem_orbit, Finset.mem_insert, Finset.mem_map]
          constructor
          · intro hsc
            by_cases hz1 : z = L1
            · exact Or.inl hz1
            · by_cases hz0 : z = L0
              · subst hz0
                have hsc_xb : (flip (m + 1) * τ).SameCycle (up x) (up b') := by
                  rw [← hL0_eq] at hsc; exact (Equiv.Perm.sameCycle_apply_right).mp hsc
                have hxb' : (flip m * τ').SameCycle x b' := (hsc_iff x b').mp hsc_xb
                exact absurd ((mem_orbit.mp ha).trans hxb') hab_not_same
              · have hne : z.1 ≠ Fin.last m := fun h => by
                  rcases z with ⟨i, c⟩; dsimp at h; subst h
                  fin_cases c
                  · exact hz0 rfl
                  · exact hz1 rfl
                let z' : Fin m × Fin 2 := (z.1.castPred hne, z.2)
                have huz : up z' = z := Prod.ext (Fin.castSucc_castPred _ hne) rfl
                exact Or.inr ⟨z', (hsc_iff x z').mp (huz.symm ▸ hsc), huz⟩
          · rintro (rfl | ⟨z', hsc', rfl⟩)
            · rw [← hL1_eq, Equiv.Perm.sameCycle_apply_right]
              exact (hsc_iff x a').mpr (mem_orbit.mp ha).symm
            · exact (hsc_iff x z').mpr hsc'
        rw [hset, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_map, not_exists, not_and]
          intro y _; exact up_pair_ne_last y 1), Finset.card_map, hτ'_spec.2 x]
      · have hset : orbit (flip (m + 1) * τ) (up x) = insert L0 ((orbit (flip m * τ') x).map up) := by
          ext z
          simp only [mem_orbit, Finset.mem_insert, Finset.mem_map]
          constructor
          · intro hsc
            by_cases hz0 : z = L0
            · exact Or.inl hz0
            · by_cases hz1 : z = L1
              · subst hz1
                have hsc_xa : (flip (m + 1) * τ).SameCycle (up x) (up a') := by
                  rw [← hL1_eq] at hsc; exact (Equiv.Perm.sameCycle_apply_right).mp hsc
                have hxa' : (flip m * τ').SameCycle x a' := (hsc_iff x a').mp hsc_xa
                exact absurd ((mem_orbit.mp hb).trans hxa').symm hab_not_same
              · have hne : z.1 ≠ Fin.last m := fun h => by
                  rcases z with ⟨i, c⟩; dsimp at h; subst h
                  fin_cases c
                  · exact hz0 rfl
                  · exact hz1 rfl
                let z' : Fin m × Fin 2 := (z.1.castPred hne, z.2)
                have huz : up z' = z := Prod.ext (Fin.castSucc_castPred _ hne) rfl
                exact Or.inr ⟨z', (hsc_iff x z').mp (huz.symm ▸ hsc), huz⟩
          · rintro (rfl | ⟨z', hsc', rfl⟩)
            · rw [← hL0_eq, Equiv.Perm.sameCycle_apply_right]
              exact (hsc_iff x b').mpr (mem_orbit.mp hb).symm
            · exact (hsc_iff x z').mpr hsc'
        rw [hset, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_map, not_exists, not_and]
          intro y _; exact up_pair_ne_last y 0), Finset.card_map, hτ'_spec.2 x]
    have hτ_orb : ∀ z : Fin (m + 1) × Fin 2, (orbit (flip (m + 1) * τ) z).card = m + 1 := by
      intro z
      by_cases hz0 : z = L0
      · subst hz0
        have hL0_eq : (flip (m + 1) * τ) (up b') = L0 := by
          change flip (m + 1) (f (up b')) = L0; rw [hf_up, if_neg hba', if_pos rfl, hflipL1]
        have hsc : (flip (m + 1) * τ).SameCycle (up b') L0 := ⟨1, by simpa using hL0_eq⟩
        rw [← orbit_eq_of_sameCycle hsc]
        exact horb_up b'
      · by_cases hz1 : z = L1
        · subst hz1
          have hL1_eq : (flip (m + 1) * τ) (up a') = L1 := by
            change flip (m + 1) (f (up a')) = L1; rw [hf_up, if_pos rfl, hflipL0]
          have hsc : (flip (m + 1) * τ).SameCycle (up a') L1 := ⟨1, by simpa using hL1_eq⟩
          rw [← orbit_eq_of_sameCycle hsc]
          exact horb_up a'
        · have hne : z.1 ≠ Fin.last m := fun h => by
            rcases z with ⟨i, c⟩; dsimp at h; subst h
            fin_cases c
            · exact hz0 rfl
            · exact hz1 rfl
          let x : Fin m × Fin 2 := (z.1.castPred hne, z.2)
          have hux : up x = z := Prod.ext (Fin.castSucc_castPred _ hne) rfl
          rw [← hux]; exact horb_up x
    exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_fpf, hτ_orb⟩⟩
  have hbij : Function.Bijective mkInv := by
    constructor
    · rintro ⟨a1, ⟨τ1, hτ1⟩⟩ ⟨a2, ⟨τ2, hτ2⟩⟩ heq
      have hτeq : (mkInv ⟨a1, ⟨τ1, hτ1⟩⟩).1 = (mkInv ⟨a2, ⟨τ2, hτ2⟩⟩).1 := congrArg Subtype.val heq
      have ha_eq : a1 = a2 := up.injective (by
        have h0 := Equiv.Perm.ext_iff.mp hτeq L0
        simpa [mkInv] using h0)
      subst ha_eq
      have hb_eq : τ1 a1 = τ2 a1 := up.injective (by
        have h1 := Equiv.Perm.ext_iff.mp hτeq L1
        simpa [mkInv, hL10] using h1)
      have hτ'_eq : τ1 = τ2 := by
        apply Equiv.ext
        intro x
        by_cases hxa : x = a1
        · subst hxa; exact hb_eq
        · by_cases hxb : x = τ1 a1
          · subst hxb
            have h1 := (Finset.mem_filter.mp hτ1).2.1
            have h2 := (Finset.mem_filter.mp hτ2).2.1
            rw [isFPFInv_apply_apply h1, hb_eq, isFPFInv_apply_apply h2]
          · have hxb2 : x ≠ τ2 a1 := hb_eq ▸ hxb
            have hx := Equiv.Perm.ext_iff.mp hτeq (up x)
            have hx1 : (mkInv ⟨a1, ⟨τ1, hτ1⟩⟩).1 (up x) = up (τ1 x) := by
              dsimp only [mkInv]
              change (if _ : up x = L0 then _ else if _ : up x = L1 then _
                else if up x = up a1 then _ else if up x = up (τ1 a1) then _ else _) = _
              rw [dif_neg (hupL0 x), dif_neg (hupL1 x),
                if_neg (up.injective.ne hxa), if_neg (up.injective.ne hxb)]
              congr 2
            have hx2 : (mkInv ⟨a1, ⟨τ2, hτ2⟩⟩).1 (up x) = up (τ2 x) := by
              dsimp only [mkInv]
              change (if _ : up x = L0 then _ else if _ : up x = L1 then _
                else if up x = up a1 then _ else if up x = up (τ2 a1) then _ else _) = _
              rw [dif_neg (hupL0 x), dif_neg (hupL1 x),
                if_neg (up.injective.ne hxa), if_neg (up.injective.ne hxb2)]
              congr 2
            rw [hx1, hx2] at hx
            exact up.injective hx
      exact Prod.ext rfl (Subtype.ext hτ'_eq)
    · rintro ⟨τ, hτ⟩
      obtain ⟨a', τ', hua, hτ', hmatch⟩ := h_fwd_spec τ hτ
      refine ⟨⟨a', ⟨τ', hτ'⟩⟩, Subtype.ext (Equiv.ext fun z => ?_)⟩
      have hτfpf := (Finset.mem_filter.mp hτ).2.1
      have hτ'a : up (τ' a') = τ L1 := by
        have := hmatch a'; rw [if_pos rfl] at this; exact this
      by_cases hz0 : z = L0
      · subst hz0
        change (if _ : L0 = L0 then up a' else _) = τ L0
        rw [dif_pos rfl, hua]
      · by_cases hz1 : z = L1
        · subst hz1
          change (if _ : L1 = L0 then _ else if _ : L1 = L1 then up (τ' a') else _) = τ L1
          rw [dif_neg hL10, dif_pos rfl, hτ'a]
        · have hne : z.1 ≠ Fin.last m := fun h => by
            rcases z with ⟨i, c⟩; dsimp at h; subst h
            fin_cases c
            · exact hz0 rfl
            · exact hz1 rfl
          let x : Fin m × Fin 2 := (z.1.castPred hne, z.2)
          have hux : up x = z := Prod.ext (Fin.castSucc_castPred _ hne) rfl
          rw [← hux]
          change (if _ : up x = L0 then _ else if _ : up x = L1 then _
            else if up x = up a' then L0 else if up x = up (τ' a') then L1 else _) = τ (up x)
          rw [dif_neg (hupL0 x), dif_neg (hupL1 x)]
          by_cases hxa : x = a'
          · subst hxa; rw [if_pos rfl, hua, isFPFInv_apply_apply hτfpf]
          · rw [if_neg (up.injective.ne hxa)]
            by_cases hxb : up x = τ L1
            · rw [if_pos (hxb.trans hτ'a.symm), hxb, isFPFInv_apply_apply hτfpf]
            · rw [if_neg (fun h => hxb (h.trans hτ'a))]
              have hm_eq := hmatch x
              rw [if_neg hxa, if_neg hxb] at hm_eq
              rw [← hm_eq]
              congr 2
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  rw [← hcard]; ring

private lemma card_singleAltCycle (m : ℕ) (hm : 1 ≤ m) :
    (SingleAltCycle m).card = (m - 1).factorial * 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using singleAltCycle_one
    | succ m' =>
      rw [card_singleAltCycle_succ (m' + 1) (by omega), ih (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [Nat.factorial_succ, pow_succ]
      ring

/-! ### Section 3: Exact count of matchings with largest alternating cycle half-length `k - r` -/

private lemma card_fpf_with_long_cycle (k r : ℕ) (hr : 2 * r < k) (hm2 : 2 ≤ k - r) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin k × Fin 2) =>
      IsFPFInv τ ∧ k - max ((flip k * τ).cycleType.sup) 1 = r).card =
      k.choose (k - r) * (k - r - 1).factorial * 2 ^ (k - r - 1) * Nat.doubleFactorial (2 * r - 1) := by
  set m := k - r with hm_def
  have hkm : k < 2 * m := by omega
  have hmr : m + r = k := by omega
  have hcond_iff : ∀ τ : Equiv.Perm (Fin k × Fin 2), IsFPFInv τ →
      (k - max ((flip k * τ).cycleType.sup) 1 = r ↔
        ∃ x : Fin k × Fin 2, (orbit (flip k * τ) x).card = m) := by
    intro τ hτ
    have hsup_le_k : max ((flip k * τ).cycleType.sup) 1 ≤ k := by
      apply max_sup_cycleType_le (by omega)
      intro x
      have hu := Finset.card_le_univ (orbit (flip k * τ) x ∪ orbit (flip k * τ) (flip k x))
      rw [Finset.card_union_of_disjoint (orbit_disjoint_sigma (flip_isFPFInv k) hτ x),
        orbit_card_sigma (flip_isFPFInv k) hτ x,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu
      omega
    constructor
    · intro heq
      have hsup : max ((flip k * τ).cycleType.sup) 1 = m := by omega
      have hsup_eq : (flip k * τ).cycleType.sup = m := by omega
      have hne : (flip k * τ).cycleType ≠ 0 := by
        intro h0; rw [h0] at hsup_eq; simp at hsup_eq; omega
      have hmem : m ∈ (flip k * τ).cycleType := hsup_eq ▸ multiset_sup_mem hne
      exact (mem_cycleType_iff_orbit hm2).mp hmem
    · rintro ⟨x, hxcard⟩
      have hge : m ≤ max ((flip k * τ).cycleType.sup) 1 := by
        rw [← hxcard]; exact orbit_card_le_max_sup_cycleType _ x
      have hle : max ((flip k * τ).cycleType.sup) 1 ≤ m := by
        apply max_sup_cycleType_le (by omega)
        intro y
        by_cases h1 : (flip k * τ).SameCycle x y
        · rw [← orbit_eq_of_sameCycle h1, hxcard]
        · by_cases h2 : (flip k * τ).SameCycle (flip k x) y
          · rw [← orbit_eq_of_sameCycle h2, orbit_card_sigma (flip_isFPFInv k) hτ, hxcard]
          · let O1 := orbit (flip k * τ) x
            let O2 := orbit (flip k * τ) (flip k x)
            let O3 := orbit (flip k * τ) y
            let O4 := orbit (flip k * τ) (flip k y)
            have hd12 : Disjoint O1 O2 := orbit_disjoint_sigma (flip_isFPFInv k) hτ x
            have hd34 : Disjoint O3 O4 := orbit_disjoint_sigma (flip_isFPFInv k) hτ y
            have hd13 : Disjoint O1 O3 := orbit_disjoint_of_not_sameCycle h1
            have hd23 : Disjoint O2 O3 := orbit_disjoint_of_not_sameCycle h2
            have hd14 : Disjoint O1 O4 := orbit_disjoint_of_not_sameCycle fun h => by
              have hi : flip k (flip k y) ∈ (orbit (flip k * τ) x).image (flip k) :=
                Finset.mem_image_of_mem _ (mem_orbit.mpr h)
              rw [orbit_image_sigma (flip_isFPFInv k) hτ x,
                isFPFInv_apply_apply (flip_isFPFInv k) y, mem_orbit] at hi
              exact h2 hi
            have hd24 : Disjoint O2 O4 := orbit_disjoint_of_not_sameCycle fun h => by
              have hi : flip k (flip k y) ∈ (orbit (flip k * τ) (flip k x)).image (flip k) :=
                Finset.mem_image_of_mem _ (mem_orbit.mpr h)
              rw [orbit_image_sigma (flip_isFPFInv k) hτ (flip k x),
                isFPFInv_apply_apply (flip_isFPFInv k) x,
                isFPFInv_apply_apply (flip_isFPFInv k) y, mem_orbit] at hi
              exact h1 hi
            have hdisj_u : Disjoint (O1 ∪ O2) (O3 ∪ O4) :=
              Finset.disjoint_union_left.mpr
                ⟨Finset.disjoint_union_right.mpr ⟨hd13, hd14⟩,
                 Finset.disjoint_union_right.mpr ⟨hd23, hd24⟩⟩
            have htot : ((O1 ∪ O2) ∪ (O3 ∪ O4)).card ≤ Fintype.card (Fin k × Fin 2) :=
              Finset.card_le_univ _
            rw [Finset.card_union_of_disjoint hdisj_u,
              Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd34] at htot
            dsimp only [O1, O2, O3, O4] at htot
            rw [orbit_card_sigma (flip_isFPFInv k) hτ x,
              orbit_card_sigma (flip_isFPFInv k) hτ y,
              hxcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot
            omega
      omega
  let T : Finset (Equiv.Perm (Fin k × Fin 2)) :=
    Finset.univ.filter fun τ => IsFPFInv τ ∧ ∃ x, (orbit (flip k * τ) x).card = m
  have hT_eq : (Finset.univ.filter fun τ : Equiv.Perm (Fin k × Fin 2) =>
      IsFPFInv τ ∧ k - max ((flip k * τ).cycleType.sup) 1 = r) = T := by
    ext τ
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hcond_iff τ h1).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (hcond_iff τ h1).mpr h2⟩⟩
  rw [hT_eq]
  let supportI (τ : Equiv.Perm (Fin k × Fin 2)) : Finset (Fin k) :=
    Finset.univ.filter fun i => (orbit (flip k * τ) (i, 0)).card = m
  let Pset := (Finset.univ : Finset (Fin k)).powersetCard m
  have hI_mem : ∀ τ ∈ T, supportI τ ∈ Pset := by
    intro τ hτ
    obtain ⟨hτfpf, x, hxcard⟩ := (Finset.mem_filter.mp hτ).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    let U := orbit (flip k * τ) x ∪ orbit (flip k * τ) (flip k x)
    have hU_card : U.card = 2 * m := by
      rw [Finset.card_union_of_disjoint (orbit_disjoint_sigma (flip_isFPFInv k) hτfpf x),
        orbit_card_sigma (flip_isFPFInv k) hτfpf x, hxcard]; omega
    have hU_eq : U = supportI τ ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨i, b⟩
      simp only [U, supportI, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true]
      constructor
      · intro hmem
        have hcb : (orbit (flip k * τ) (i, b)).card = m := by
          rcases hmem with h1 | h2
          · rw [← orbit_eq_of_sameCycle (mem_orbit.mp h1), hxcard]
          · rw [← orbit_eq_of_sameCycle (mem_orbit.mp h2),
              orbit_card_sigma (flip_isFPFInv k) hτfpf x, hxcard]
        fin_cases b
        · exact hcb
        · exact (orbit_card_sigma (flip_isFPFInv k) hτfpf (i, 0)).symm.trans hcb
      · intro hci
        have hcb : (orbit (flip k * τ) (i, b)).card = m := by
          fin_cases b
          · exact hci
          · exact (orbit_card_sigma (flip_isFPFInv k) hτfpf (i, 0)).trans hci
        by_contra hnot
        have hnot1 : (i, b) ∉ orbit (flip k * τ) x := fun h => hnot (Or.inl h)
        have hnot2 : (i, b) ∉ orbit (flip k * τ) (flip k x) := fun h => hnot (Or.inr h)
        have hd13 := orbit_disjoint_of_not_sameCycle (fun h => hnot1 (mem_orbit.mpr h))
        have hd23 := orbit_disjoint_of_not_sameCycle (fun h => hnot2 (mem_orbit.mpr h))
        have hdisj : Disjoint U (orbit (flip k * τ) (i, b)) :=
          Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
        have hnot_flip : ¬ (flip k * τ).SameCycle x (flip k (i, b)) ∧
            ¬ (flip k * τ).SameCycle (flip k x) (flip k (i, b)) := by
          constructor
          · intro h
            have hi : flip k (flip k (i, b)) ∈ (orbit (flip k * τ) x).image (flip k) :=
              Finset.mem_image_of_mem _ (mem_orbit.mpr h)
            rw [orbit_image_sigma (flip_isFPFInv k) hτfpf x,
              isFPFInv_apply_apply (flip_isFPFInv k), mem_orbit] at hi
            exact hnot2 (mem_orbit.mpr hi)
          · intro h
            have hi : flip k (flip k (i, b)) ∈ (orbit (flip k * τ) (flip k x)).image (flip k) :=
              Finset.mem_image_of_mem _ (mem_orbit.mpr h)
            rw [orbit_image_sigma (flip_isFPFInv k) hτfpf (flip k x),
              isFPFInv_apply_apply (flip_isFPFInv k),
              isFPFInv_apply_apply (flip_isFPFInv k), mem_orbit] at hi
            exact hnot1 (mem_orbit.mpr hi)
        let V := orbit (flip k * τ) (i, b) ∪ orbit (flip k * τ) (flip k (i, b))
        have hV_card : V.card = 2 * m := by
          rw [Finset.card_union_of_disjoint (orbit_disjoint_sigma (flip_isFPFInv k) hτfpf (i, b)),
            orbit_card_sigma (flip_isFPFInv k) hτfpf (i, b), hcb]; omega
        have hdisjUV : Disjoint U V := Finset.disjoint_union_right.mpr
          ⟨hdisj, Finset.disjoint_union_left.mpr
            ⟨orbit_disjoint_of_not_sameCycle hnot_flip.1,
             orbit_disjoint_of_not_sameCycle hnot_flip.2⟩⟩
        have htot4 := Finset.card_le_univ (U ∪ V)
        rw [Finset.card_union_of_disjoint hdisjUV, hU_card, hV_card,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot4
        omega
    have hcard_prod : (supportI τ ×ˢ (Finset.univ : Finset (Fin 2))).card = 2 * m := by
      rw [← hU_eq, hU_card]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard_prod
    omega
  have hT_biUnion : T = Pset.biUnion (fun I => T.filter fun τ => supportI τ = I) := by
    ext τ
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun h => ⟨supportI τ, hI_mem τ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have hdisj_P : (Pset : Set (Finset (Fin k))).PairwiseDisjoint
      (fun I => T.filter fun τ => supportI τ = I) := by
    intro I1 _ I2 _ hne
    refine Finset.disjoint_left.mpr fun τ h1 h2 => hne ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have hfiber : ∀ I ∈ Pset,
      (T.filter fun τ => supportI τ = I).card =
        (m - 1).factorial * 2 ^ (m - 1) * Nat.doubleFactorial (2 * r - 1) := by
    intro I hI
    have hIcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
    let eI : ↥I ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIcard])
    let M_rest : Finset (Equiv.Perm (↥Iᶜ × Fin 2)) :=
      Finset.univ.filter fun ρ => IsFPFInv ρ
    have hMrest_card : M_rest.card = Nat.doubleFactorial (2 * r - 1) := by
      have hc : Fintype.card (↥Iᶜ × Fin 2) = 2 * r := by
        rw [Fintype.card_prod, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
          Fintype.card_fin, hIcard]
        omega
      convert card_fpf_inv r (↥Iᶜ × Fin 2) hc using 1
      congr 1
      ext ρ
      simp [M_rest, IsFPFInv]
    let emb : Fin m × Fin 2 ↪ Fin k × Fin 2 :=
      ⟨fun q => ((eI.symm q.1).1, q.2), fun ⟨i1, b1⟩ ⟨i2, b2⟩ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (eI.symm.injective (Subtype.ext h.1)) h.2⟩
    let combineFun : Equiv.Perm (Fin m × Fin 2) → Equiv.Perm (↥Iᶜ × Fin 2) →
        Fin k × Fin 2 → Fin k × Fin 2 := fun τ1 τ2 p =>
      if hp : p.1 ∈ I then
        let q := τ1 (eI ⟨p.1, hp⟩, p.2)
        ((eI.symm q.1).1, q.2)
      else
        let q := τ2 (⟨p.1, Finset.mem_compl.mpr hp⟩, p.2)
        (q.1.1, q.2)
    let combine : {τ1 : Equiv.Perm (Fin m × Fin 2) // τ1 ∈ SingleAltCycle m} ×
        {τ2 : Equiv.Perm (↥Iᶜ × Fin 2) // τ2 ∈ M_rest} →
        {τ : Equiv.Perm (Fin k × Fin 2) // τ ∈ T.filter fun τ => supportI τ = I} :=
      fun ⟨⟨τ1, hτ1⟩, ⟨τ2, hτ2⟩⟩ => by
        have hτ1_spec := (Finset.mem_filter.mp hτ1).2
        have hτ2_spec := (Finset.mem_filter.mp hτ2).2
        have hf_mem : ∀ p, (combineFun τ1 τ2 p).1 ∈ I ↔ p.1 ∈ I := fun p => by
          dsimp only [combineFun]
          split_ifs with hp
          · exact ⟨fun _ => hp, fun _ => (eI.symm _).2⟩
          · exact ⟨fun h => absurd h (Finset.mem_compl.mp (τ2 (⟨p.1, Finset.mem_compl.mpr hp⟩, p.2)).1.2),
              fun h => absurd h hp⟩
        have hf_inv : ∀ p, combineFun τ1 τ2 (combineFun τ1 τ2 p) = p := fun p => by
          rcases p with ⟨i, b⟩
          by_cases hi : i ∈ I
          · have h1 : combineFun τ1 τ2 (i, b) =
                ((eI.symm (τ1 (eI ⟨i, hi⟩, b)).1).1, (τ1 (eI ⟨i, hi⟩, b)).2) := by
              dsimp only [combineFun]; rw [dif_pos hi]
            rw [h1]
            dsimp only [combineFun]
            rw [dif_pos (eI.symm _).2]
            have hsub : (⟨(eI.symm (τ1 (eI ⟨i, hi⟩, b)).1).1, (eI.symm _).2⟩ : ↥I) =
                eI.symm (τ1 (eI ⟨i, hi⟩, b)).1 := Subtype.ext rfl
            rw [hsub, Equiv.apply_symm_apply, Prod.mk.eta, isFPFInv_apply_apply hτ1_spec.1]
            simp
          · have h1 : combineFun τ1 τ2 (i, b) = ((τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).1.1,
                (τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).2) := by
              dsimp only [combineFun]; rw [dif_neg hi]
            rw [h1]
            dsimp only [combineFun]
            have hni : (τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).1.1 ∉ I :=
              Finset.mem_compl.mp (τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).1.2
            rw [dif_neg hni]
            have hsub : (⟨(τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).1.1, Finset.mem_compl.mpr hni⟩ : ↥Iᶜ) =
                (τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).1 := Subtype.ext rfl
            rw [hsub, Prod.mk.eta, isFPFInv_apply_apply hτ2_spec]
        let τ : Equiv.Perm (Fin k × Fin 2) := ⟨combineFun τ1 τ2, combineFun τ1 τ2, hf_inv, hf_inv⟩
        have hmem_fiber : τ ∈ T.filter fun τ => supportI τ = I := by
          have hτ_fpf : IsFPFInv τ := by
            refine ⟨Equiv.ext hf_inv, fun p => ?_⟩
            rcases p with ⟨i, b⟩
            change combineFun τ1 τ2 (i, b) ≠ (i, b)
            dsimp only [combineFun]
            split_ifs with hi
            · intro h
              have h1 : (eI.symm (τ1 (eI ⟨i, hi⟩, b)).1).1 = i := congrArg Prod.fst h
              have h2 : (τ1 (eI ⟨i, hi⟩, b)).2 = b := congrArg Prod.snd h
              have h3 : (τ1 (eI ⟨i, hi⟩, b)).1 = eI ⟨i, hi⟩ := by
                apply eI.symm.injective; exact Subtype.ext (by simpa using h1)
              exact hτ1_spec.1.2 (eI ⟨i, hi⟩, b) (Prod.ext h3 h2)
            · intro h
              have h1 : (τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).1.1 = i := congrArg Prod.fst h
              have h2 : (τ2 (⟨i, Finset.mem_compl.mpr hi⟩, b)).2 = b := congrArg Prod.snd h
              exact hτ2_spec.2 (⟨i, Finset.mem_compl.mpr hi⟩, b) (Prod.ext (Subtype.ext h1) h2)
          have horb_in : ∀ (i : ↥I) (b : Fin 2), (orbit (flip k * τ) (i.1, b)).card = m := by
            intro i b
            have hstep_emb : ∀ q : Fin m × Fin 2, (flip k * τ) (emb q) = emb ((flip m * τ1) q) := by
              intro ⟨j, c⟩
              change flip k (combineFun τ1 τ2 ((eI.symm j).1, c)) = _
              dsimp only [combineFun, emb]
              rw [dif_pos (eI.symm j).2]
              have hsub : (⟨(eI.symm j).1, (eI.symm j).2⟩ : ↥I) = eI.symm j := Subtype.ext rfl
              rw [hsub, Equiv.apply_symm_apply]
              rfl
            have hpow_emb : ∀ (n : ℕ) (q : Fin m × Fin 2),
                ((flip k * τ) ^ n) (emb q) = emb (((flip m * τ1) ^ n) q) := by
              intro n
              induction n with
              | zero => intro q; simp
              | succ n ih =>
                intro q
                rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep_emb, ← Equiv.Perm.mul_apply, ← pow_succ']
            have heq_orb : orbit (flip k * τ) (i.1, b) = (orbit (flip m * τ1) (eI i, b)).map emb := by
              have hi_emb : emb (eI i, b) = (i.1, b) := by
                change ((eI.symm (eI i)).1, b) = (i.1, b); simp
              ext z
              simp only [mem_orbit, Finset.mem_map]
              constructor
              · intro hsc
                obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc
                rw [← hi_emb, hpow_emb]
                exact ⟨((flip m * τ1) ^ n) (eI i, b), ⟨(n : ℤ), by rw [zpow_natCast]⟩, rfl⟩
              · rintro ⟨q, hsc', rfl⟩
                obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc'
                rw [← hi_emb, ← hpow_emb]
                exact ⟨(n : ℤ), by rw [zpow_natCast]⟩
            rw [heq_orb, Finset.card_map, hτ1_spec.2]
          have horb_out : ∀ i : Fin k, i ∉ I → (orbit (flip k * τ) (i, 0)).card < m := by
            intro i hi
            have hinvσ : ∀ p ∈ Iᶜ ×ˢ (Finset.univ : Finset (Fin 2)),
                flip k p ∈ Iᶜ ×ˢ (Finset.univ : Finset (Fin 2)) := by
              intro ⟨j, c⟩ hp; simpa [flip] using hp
            have hinvτ : ∀ p ∈ Iᶜ ×ˢ (Finset.univ : Finset (Fin 2)),
                τ p ∈ Iᶜ ×ˢ (Finset.univ : Finset (Fin 2)) := by
              intro ⟨j, c⟩ hp
              simp only [Finset.mem_product, Finset.mem_compl, Finset.mem_univ, and_true] at hp ⊢
              exact (hf_mem (j, c)).not.mpr hp
            have hp0 : (i, 0) ∈ Iᶜ ×ˢ (Finset.univ : Finset (Fin 2)) := by simp [hi]
            have hsub1 := orbit_subset_of_invariant hinvσ hinvτ hp0
            have hsub2 := orbit_subset_of_invariant hinvσ hinvτ (hinvσ _ hp0)
            have hu := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
            rw [Finset.card_union_of_disjoint (orbit_disjoint_sigma (flip_isFPFInv k) hτ_fpf _),
              orbit_card_sigma (flip_isFPFInv k) hτ_fpf _,
              Finset.card_product, Finset.card_compl, Finset.card_univ,
              Fintype.card_fin, Fintype.card_fin, hIcard] at hu
            omega
          have hsupp : supportI τ = I := by
            ext i
            simp only [supportI, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ I
            · exact ⟨fun _ => hi, fun _ => horb_in ⟨i, hi⟩ 0⟩
            · exact ⟨fun h => absurd h (ne_of_lt (horb_out i hi)), fun h => absurd h hi⟩
          have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i0, hi0⟩ := hI_ne
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_fpf,
            ⟨(i0, 0), horb_in ⟨i0, hi0⟩ 0⟩⟩, hsupp⟩
        exact ⟨τ, hmem_fiber⟩
    have hbij : Function.Bijective combine := by
      constructor
      · rintro ⟨⟨τ1, hτ1⟩, ⟨τ2, hτ2⟩⟩ ⟨⟨τ1', hτ1'⟩, ⟨τ2', hτ2'⟩⟩ heq
        have hτeq : (combine ⟨⟨τ1, hτ1⟩, ⟨τ2, hτ2⟩⟩).1 = (combine ⟨⟨τ1', hτ1'⟩, ⟨τ2', hτ2'⟩⟩).1 :=
          congrArg Subtype.val heq
        have h1 : τ1 = τ1' := by
          apply Equiv.ext
          rintro ⟨j, c⟩
          have hj : combineFun τ1 τ2 ((eI.symm j).1, c) = combineFun τ1' τ2' ((eI.symm j).1, c) :=
            Equiv.Perm.ext_iff.mp hτeq ((eI.symm j).1, c)
          dsimp only [combineFun] at hj
          rw [dif_pos (eI.symm j).2, dif_pos (eI.symm j).2] at hj
          have hsub : (⟨(eI.symm j).1, (eI.symm j).2⟩ : ↥I) = eI.symm j := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply] at hj
          simp only [Prod.mk.injEq] at hj
          exact Prod.ext (eI.symm.injective (Subtype.ext hj.1)) hj.2
        have h2 : τ2 = τ2' := by
          apply Equiv.ext
          rintro ⟨⟨j, hj⟩, c⟩
          have hni : j ∉ I := Finset.mem_compl.mp hj
          have hjeq : combineFun τ1 τ2 (j, c) = combineFun τ1' τ2' (j, c) :=
            Equiv.Perm.ext_iff.mp hτeq (j, c)
          dsimp only [combineFun] at hjeq
          rw [dif_neg hni, dif_neg hni] at hjeq
          simp only [Prod.mk.injEq] at hjeq
          exact Prod.ext (Subtype.ext hjeq.1) hjeq.2
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · rintro ⟨τ, hτ⟩
        obtain ⟨hτT, hsupp⟩ := Finset.mem_filter.mp hτ
        have hτfpf := (Finset.mem_filter.mp hτT).2.1
        have hτ_in : ∀ p : Fin k × Fin 2, p.1 ∈ I → (τ p).1 ∈ I := by
          intro ⟨i, b⟩ hi
          have hci : (orbit (flip k * τ) (i, 0)).card = m := by
            have : i ∈ supportI τ := hsupp.symm ▸ hi
            exact (Finset.mem_filter.mp this).2
          have hcb : (orbit (flip k * τ) (i, b)).card = m := by
            fin_cases b
            · exact hci
            · exact (orbit_card_sigma (flip_isFPFInv k) hτfpf (i, 0)).trans hci
          have hsc_step : (flip k * τ).SameCycle (i, b) (flip k (τ (i, b))) :=
            ⟨1, by simp [Equiv.Perm.mul_apply]⟩
          have hnext : (orbit (flip k * τ) (flip k (τ (i, b)))).card = m := by
            rw [← orbit_eq_of_sameCycle hsc_step, hcb]
          have hτb : (orbit (flip k * τ) (τ (i, b))).card = m := by
            exact (orbit_card_sigma (flip_isFPFInv k) hτfpf (τ (i, b))).symm.trans hnext
          have hτ0 : (orbit (flip k * τ) ((τ (i, b)).1, 0)).card = m := by
            rcases heq : τ (i, b) with ⟨j, c⟩
            rw [heq] at hτb
            fin_cases c
            · exact hτb
            · exact (orbit_card_sigma (flip_isFPFInv k) hτfpf (j, 0)).symm.trans hτb
          rw [← hsupp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0⟩
        have hτ_out : ∀ p : Fin k × Fin 2, p.1 ∉ I → (τ p).1 ∉ I := by
          intro p hp hmem
          have := hτ_in (τ p) hmem
          rw [isFPFInv_apply_apply hτfpf] at this
          exact hp this
        let g1 : Fin m × Fin 2 → Fin m × Fin 2 := fun q =>
          (eI ⟨(τ ((eI.symm q.1).1, q.2)).1, hτ_in _ (eI.symm q.1).2⟩, (τ ((eI.symm q.1).1, q.2)).2)
        have hg1_inv : ∀ q, g1 (g1 q) = q := fun ⟨j, c⟩ => by
          simp only [g1, Equiv.symm_apply_apply, Prod.mk.eta, isFPFInv_apply_apply hτfpf,
            Subtype.coe_eta, Equiv.apply_symm_apply]
        let τ1 : Equiv.Perm (Fin m × Fin 2) := ⟨g1, g1, hg1_inv, hg1_inv⟩
        have hτ1_fpf : IsFPFInv τ1 := by
          constructor
          · exact Equiv.ext hg1_inv
          · rintro ⟨j, c⟩ h
            change g1 (j, c) = (j, c) at h
            simp only [g1, Prod.mk.injEq] at h
            have h1' : (τ ((eI.symm j).1, c)).1 = (eI.symm j).1 := by
              have := congrArg (fun x => (eI.symm x).1) h.1
              simpa using this
            exact hτfpf.2 ((eI.symm j).1, c) (Prod.ext h1' h.2)
        have hτ1_orb : ∀ q : Fin m × Fin 2, (orbit (flip m * τ1) q).card = m := by
          intro ⟨j, c⟩
          have hstep : ∀ q, (flip k * τ) (emb q) = emb ((flip m * τ1) q) := fun ⟨j', c'⟩ => by
            change flip k (τ ((eI.symm j').1, c')) = ((eI.symm (eI ⟨(τ ((eI.symm j').1, c')).1,
              hτ_in _ (eI.symm j').2⟩)).1, (τ ((eI.symm j').1, c')).2 + 1)
            rw [Equiv.symm_apply_apply]
            rfl
          have hpow : ∀ (n : ℕ) (q : Fin m × Fin 2),
              ((flip k * τ) ^ n) (emb q) = emb (((flip m * τ1) ^ n) q) := by
            intro n; induction n with
            | zero => intro q; simp
            | succ n ih =>
              intro q
              rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, ← Equiv.Perm.mul_apply, ← pow_succ']
          have heq_orb : orbit (flip k * τ) (emb (j, c)) = (orbit (flip m * τ1) (j, c)).map emb := by
            ext z
            simp only [mem_orbit, Finset.mem_map]
            constructor
            · intro hsc
              obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc
              rw [hpow]; exact ⟨_, ⟨(n : ℤ), by rw [zpow_natCast]⟩, rfl⟩
            · rintro ⟨q, hsc', rfl⟩
              obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc'
              rw [← hpow]; exact ⟨(n : ℤ), by rw [zpow_natCast]⟩
          have hcj : (orbit (flip k * τ) ((eI.symm j).1, 0)).card = m := by
            have : (eI.symm j).1 ∈ supportI τ := hsupp.symm ▸ (eI.symm j).2
            exact (Finset.mem_filter.mp this).2
          have hcjc : (orbit (flip k * τ) (emb (j, c))).card = m := by
            change (orbit (flip k * τ) ((eI.symm j).1, c)).card = m
            fin_cases c
            · exact hcj
            · exact (orbit_card_sigma (flip_isFPFInv k) hτfpf ((eI.symm j).1, 0)).trans hcj
          rw [heq_orb, Finset.card_map] at hcjc
          exact hcjc
        let g2 : ↥Iᶜ × Fin 2 → ↥Iᶜ × Fin 2 := fun q =>
          (⟨(τ (q.1.1, q.2)).1, Finset.mem_compl.mpr (hτ_out _ (Finset.mem_compl.mp q.1.2))⟩,
            (τ (q.1.1, q.2)).2)
        have hg2_inv : ∀ q, g2 (g2 q) = q := fun ⟨⟨j, hj⟩, c⟩ => by
          simp only [g2, Prod.mk.eta, isFPFInv_apply_apply hτfpf]
        let τ2 : Equiv.Perm (↥Iᶜ × Fin 2) := ⟨g2, g2, hg2_inv, hg2_inv⟩
        have hτ2_fpf : IsFPFInv τ2 := by
          constructor
          · exact Equiv.ext hg2_inv
          · rintro ⟨⟨j, hj⟩, c⟩ h
            change g2 (⟨j, hj⟩, c) = (⟨j, hj⟩, c) at h
            simp only [g2, Prod.mk.injEq, Subtype.mk.injEq] at h
            exact hτfpf.2 (j, c) (Prod.ext h.1 h.2)
        refine ⟨⟨⟨τ1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ1_fpf, hτ1_orb⟩⟩,
          ⟨τ2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ2_fpf⟩⟩⟩,
          Subtype.ext (Equiv.ext fun ⟨i, b⟩ => ?_)⟩
        change combineFun τ1 τ2 (i, b) = τ (i, b)
        dsimp only [combineFun]
        split_ifs with hi
        · dsimp only [τ1, g1]
          simp
        · dsimp only [τ2, g2]
          simp
    have hcard := Fintype.card_of_bijective hbij
    simp only [Fintype.card_prod, Fintype.card_coe] at hcard
    rw [← hcard, card_singleAltCycle m (by omega), hMrest_card]
  rw [hT_biUnion, Finset.card_biUnion hdisj_P, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

/-! ### Section 4: Partial-fraction polynomial identity and telescoping row sum -/

private lemma doubleFactorial_odd_succ (m : ℕ) :
    (Nat.doubleFactorial (2 * (m + 1) - 1) : ℚ) =
      (2 * (m : ℚ) + 1) * (Nat.doubleFactorial (2 * m - 1) : ℚ) := by
  cases m with
  | zero => norm_num
  | succ m' =>
    have h1 : 2 * (m' + 1 + 1) - 1 = (2 * m' + 1) + 2 := by omega
    have h2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    push_cast; ring

private lemma doubleFactorial_eq_choose (m : ℕ) :
    (Nat.doubleFactorial (2 * m - 1) : ℚ) / ((2 : ℚ) ^ m * (m.factorial : ℚ)) =
      (Nat.choose (2 * m) m : ℚ) / (4 : ℚ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 := doubleFactorial_odd_succ m
    have h2 : (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) * ((m : ℚ) + 1) =
        (2 * (2 * (m : ℚ) + 1)) * (Nat.choose (2 * m) m : ℚ) := by
      have hch1 : (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial =
          (2 * (m + 1)).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
        rwa [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at this
      have hch0 : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rwa [show 2 * m - m = m by omega] at this
      have hfac2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
        have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
      have hq1 : (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) * ((m + 1).factorial : ℚ) *
          ((m + 1).factorial : ℚ) = ((2 * (m + 1)).factorial : ℚ) := by exact_mod_cast hch1
      have hq0 : (Nat.choose (2 * m) m : ℚ) * (m.factorial : ℚ) * (m.factorial : ℚ) =
          ((2 * m).factorial : ℚ) := by exact_mod_cast hch0
      have hqf2 : ((2 * (m + 1)).factorial : ℚ) =
          (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ) := by
        have : ((2 * (m + 1)).factorial : ℚ) =
            ((2 * m + 2) * (2 * m + 1) * (2 * m).factorial : ℕ) := by exact_mod_cast hfac2
        push_cast at this; linarith
      have hfm : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne_f : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hne_m1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      rw [hfm, hqf2, ← hq0] at hq1
      have hcancel : ((m : ℚ) + 1) * ((m.factorial : ℚ) * (m.factorial : ℚ)) *
          ((Nat.choose (2 * (m + 1)) (m + 1) : ℚ) * ((m : ℚ) + 1) -
            (2 * (2 * (m : ℚ) + 1)) * (Nat.choose (2 * m) m : ℚ)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hcancel with h0 | h0
      · exfalso
        have : (0 : ℚ) < ((m : ℚ) + 1) * ((m.factorial : ℚ) * (m.factorial : ℚ)) := by
          have : (0 : ℚ) < (m.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos m
          positivity
        linarith
      · linarith
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, hfac, pow_succ, pow_succ]
    have hch_eq : (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
        (2 * (2 * (m : ℚ) + 1)) * (Nat.choose (2 * m) m : ℚ) / ((m : ℚ) + 1) :=
      eq_div_of_mul_eq hm1 h2
    rw [hch_eq]
    have hfac_ne : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hsub : (2 * (m : ℚ) + 1) * (Nat.doubleFactorial (2 * m - 1) : ℚ) /
        ((2 : ℚ) ^ m * 2 * (((m : ℚ) + 1) * (m.factorial : ℚ))) =
        (2 * (m : ℚ) + 1) / (2 * ((m : ℚ) + 1)) *
          ((Nat.doubleFactorial (2 * m - 1) : ℚ) / ((2 : ℚ) ^ m * (m.factorial : ℚ))) := by
      field_simp
    rw [hsub, ih]
    field_simp
    ring

private lemma prod_odd_down (n : ℕ) :
    ∏ j ∈ Finset.range n, ((2 * (n : ℚ) - (2 * (j : ℚ) + 1))) =
      (Nat.doubleFactorial (2 * n - 1) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ']
    have hshift : ∏ j ∈ Finset.range n, (2 * ((n + 1 : ℕ) : ℚ) - (2 * ((j + 1 : ℕ) : ℚ) + 1)) =
        ∏ j ∈ Finset.range n, (2 * (n : ℚ) - (2 * (j : ℚ) + 1)) := by
      apply Finset.prod_congr rfl
      intro j _; push_cast; ring
    rw [hshift, ih, doubleFactorial_odd_succ]
    push_cast; ring

private lemma prod_odd_neg (n : ℕ) :
    ∏ j ∈ Finset.range n, (-(2 * (j : ℚ) + 1)) =
      (-1 : ℚ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, doubleFactorial_odd_succ, pow_succ]
    ring

private lemma prod_sub_left (r : ℕ) :
    ∏ j ∈ Finset.range r, ((r : ℚ) - (j : ℚ)) = (r.factorial : ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ']
    have hshift : ∏ j ∈ Finset.range r, (((r + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) =
        ∏ j ∈ Finset.range r, ((r : ℚ) - (j : ℚ)) := by
      apply Finset.prod_congr rfl; intro j _; push_cast; ring
    rw [hshift, ih, Nat.factorial_succ]
    push_cast; ring

private lemma prod_sub_right (m : ℕ) :
    ∏ j ∈ Finset.range m, (-((j : ℚ) + 1)) = (-1 : ℚ) ^ m * (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    push_cast; ring

private lemma natDegree_sum_le_bound {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → Polynomial ℚ) (d : ℕ) (h : ∀ a ∈ s, (f a).natDegree ≤ d) :
    (∑ a ∈ s, f a).natDegree ≤ d := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

private lemma partial_fraction_poly (s : ℕ) (hs : 1 ≤ s) (x : ℚ) :
    (∑ r ∈ Finset.range s,
      ((Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r) *
      ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℚ) / (4 : ℚ) ^ (s - 1 - r)) *
      ∏ j ∈ (Finset.range s).erase r, (x - (j : ℚ))) =
    (1 / (2 : ℚ) ^ (s - 1)) * ∏ j ∈ Finset.range (s - 1), (2 * x - (2 * (j : ℚ) + 1)) := by
  let c : ℕ → ℚ := fun m => (Nat.choose (2 * m) m : ℚ) / (4 : ℚ) ^ m
  let P : Polynomial ℚ := ∑ r ∈ Finset.range s,
    C (c r * c (s - 1 - r)) * ∏ j ∈ (Finset.range s).erase r, (X - C (j : ℚ))
  let Q : Polynomial ℚ :=
    C (1 / (2 : ℚ) ^ (s - 1)) * ∏ j ∈ Finset.range (s - 1), (C 2 * X - C (2 * (j : ℚ) + 1))
  have hP_deg : P.natDegree < s := by
    have hle : P.natDegree ≤ s - 1 := by
      apply natDegree_sum_le_bound
      intro r hr
      have hprod_deg : (∏ j ∈ (Finset.range s).erase r, (X - C (j : ℚ))).natDegree ≤ s - 1 := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        have h1 : ∀ j ∈ (Finset.range s).erase r, (X - C (j : ℚ)).natDegree ≤ 1 := fun j _ => by
          rw [Polynomial.natDegree_X_sub_C]
        refine le_trans (Finset.sum_le_sum h1) ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hr, Finset.card_range]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) hprod_deg
    omega
  have hQ_deg : Q.natDegree < s := by
    have hprod_deg : (∏ j ∈ Finset.range (s - 1), (C 2 * X - C (2 * (j : ℚ) + 1))).natDegree ≤ s - 1 := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have h1 : ∀ j ∈ Finset.range (s - 1), (C 2 * X - C (2 * (j : ℚ) + 1)).natDegree ≤ 1 := fun j _ => by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        have hc0 : (C (2 * (j : ℚ) + 1)).natDegree = 0 := Polynomial.natDegree_C _
        have hcx : (C (2 : ℚ) * X).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_C_mul_le 2 X) (by simp)
        omega
      refine le_trans (Finset.sum_le_sum h1) ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    have hle : Q.natDegree ≤ s - 1 := le_trans (Polynomial.natDegree_C_mul_le _ _) hprod_deg
    omega
  have heval_eq : ∀ r ∈ Finset.range s, P.eval (r : ℚ) = Q.eval (r : ℚ) := by
    intro r hr
    have hrs : r < s := Finset.mem_range.mp hr
    have hPeval : P.eval (r : ℚ) =
        c r * c (s - 1 - r) * ∏ j ∈ (Finset.range s).erase r, ((r : ℚ) - (j : ℚ)) := by
      dsimp only [P]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single r]
      · simp [Polynomial.eval_prod]
      · intro r' hr' hne
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hzero : ∏ j ∈ (Finset.range s).erase r', (X - C (j : ℚ)).eval (r : ℚ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hr⟩) (by simp)
        rw [hzero, mul_zero]
      · intro hnr; exact absurd hr hnr
    have hprod_erase : ∏ j ∈ (Finset.range s).erase r, ((r : ℚ) - (j : ℚ)) =
        (r.factorial : ℚ) * ((-1 : ℚ) ^ (s - 1 - r) * ((s - 1 - r).factorial : ℚ)) := by
      have hsplit : (Finset.range s).erase r =
          Finset.range r ∪ (Finset.range (s - 1 - r)).image (fun j => r + 1 + j) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hjr, hjs⟩
          rcases lt_or_gt_of_ne hjr with hlt | hgt
          · exact Or.inl hlt
          · exact Or.inr ⟨j - (r + 1), by omega, by omega⟩
        · rintro (hlt | ⟨t, ht, rfl⟩)
          · exact ⟨by omega, by omega⟩
          · exact ⟨by omega, by omega⟩
      have hdisj : Disjoint (Finset.range r)
          ((Finset.range (s - 1 - r)).image (fun j => r + 1 + j)) := by
        refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
        rw [Finset.mem_range] at h1
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
        omega
      rw [hsplit, Finset.prod_union hdisj, prod_sub_left,
        Finset.prod_image (fun a _ b _ h => by omega)]
      congr 1
      have hshift : ∏ j ∈ Finset.range (s - 1 - r), ((r : ℚ) - ((r + 1 + j : ℕ) : ℚ)) =
          ∏ j ∈ Finset.range (s - 1 - r), (-((j : ℚ) + 1)) := by
        apply Finset.prod_congr rfl; intro j _; push_cast; ring
      rw [hshift, prod_sub_right]
    have hQeval : Q.eval (r : ℚ) =
        (1 / (2 : ℚ) ^ (s - 1)) *
          ((Nat.doubleFactorial (2 * r - 1) : ℚ) *
            ((-1 : ℚ) ^ (s - 1 - r) * (Nat.doubleFactorial (2 * (s - 1 - r) - 1) : ℚ))) := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      have hsplit : Finset.range (s - 1) =
          Finset.range r ∪ (Finset.range (s - 1 - r)).image (fun j => r + j) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hj
          rcases lt_or_ge j r with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr ⟨j - r, by omega, by omega⟩
        · rintro (hlt | ⟨t, ht, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.range r)
          ((Finset.range (s - 1 - r)).image (fun j => r + j)) := by
        refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
        rw [Finset.mem_range] at h1
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
        omega
      rw [hsplit, Finset.prod_union hdisj,
        Finset.prod_image (fun a _ b _ h => by omega)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [prod_odd_down]
      congr 1
      have hshift : ∏ j ∈ Finset.range (s - 1 - r), (2 * (r : ℚ) - (2 * ((r + j : ℕ) : ℚ) + 1)) =
          ∏ j ∈ Finset.range (s - 1 - r), (-(2 * (j : ℚ) + 1)) := by
        apply Finset.prod_congr rfl; intro j _; push_cast; ring
      rw [hshift, prod_odd_neg]
    rw [hPeval, hprod_erase, hQeval]
    dsimp only [c]
    rw [← doubleFactorial_eq_choose r, ← doubleFactorial_eq_choose (s - 1 - r)]
    have hpow2 : (2 : ℚ) ^ (s - 1) = (2 : ℚ) ^ r * (2 : ℚ) ^ (s - 1 - r) := by
      rw [← pow_add]; congr 1; omega
    have hfac1 : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hfac2 : ((s - 1 - r).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (s - 1 - r)
    rw [hpow2]
    field_simp
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (P - Q).natDegree < s :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt hP_deg hQ_deg)
    let pts : Finset ℚ := (Finset.range s).image (fun r : ℕ => (r : ℚ))
    have hpts_card : pts.card = s := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub_roots : pts ⊆ (P - Q).roots.toFinset := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, heval_eq r hr, sub_self]
    have hcard_le : pts.card ≤ (P - Q).roots.card :=
      le_trans (Finset.card_le_card hsub_roots) (Multiset.toFinset_card_le _)
    have hdeg_ge : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    omega
  have hxe := congrArg (fun p => p.eval x) hPQ
  dsimp only [P, Q, c] at hxe
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_prod] using hxe

private lemma term_telescope (k s : ℕ) (hs : 1 ≤ s) (hsk : 2 * s ≤ k) :
    (∑ r ∈ Finset.range s,
      ((k.choose (k - r) * (k - r - 1).factorial * 2 ^ (k - r - 1) *
          Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
      ((2 * ((k : ℝ) - 2 * s + 1) /
        ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
      ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r)))) =
    (Nat.doubleFactorial (2 * k - 1) : ℝ) /
      ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ)) -
    (Nat.doubleFactorial (2 * k - 1) : ℝ) /
      ((Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) *
        (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)) := by
  suffices hq :
      (∑ r ∈ Finset.range s,
        ((k.choose (k - r) * (k - r - 1).factorial * 2 ^ (k - r - 1) *
            Nat.doubleFactorial (2 * r - 1) : ℕ) : ℚ) *
        ((2 * ((k : ℚ) - 2 * s + 1) /
          ((Nat.doubleFactorial (2 * s - 1) : ℚ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℚ))) *
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℚ) / 4 ^ (s - 1 - r)))) =
      (Nat.doubleFactorial (2 * k - 1) : ℚ) /
        ((Nat.doubleFactorial (2 * s - 1) : ℚ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℚ)) -
      (Nat.doubleFactorial (2 * k - 1) : ℚ) /
        ((Nat.doubleFactorial (2 * (s - 1) - 1) : ℚ) *
          (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℚ)) by
    have := congrArg (Rat.cast (K := ℝ)) hq
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_add,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using this
  have hN_eq : ∀ r ∈ Finset.range s,
      ((k.choose (k - r) * (k - r - 1).factorial * 2 ^ (k - r - 1) *
          Nat.doubleFactorial (2 * r - 1) : ℕ) : ℚ) =
      (k.factorial : ℚ) * (2 : ℚ) ^ (k - 1) / ((k : ℚ) - (r : ℚ)) *
        ((Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r) := by
    intro r hr
    have hrs : r < s := Finset.mem_range.mp hr
    rw [← doubleFactorial_eq_choose r]
    have hch : (k.choose (k - r) : ℚ) * ((k - r).factorial : ℚ) * (r.factorial : ℚ) =
        (k.factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show k - r ≤ k by omega)
      rw [show k - (k - r) = r by omega] at hnat
      exact_mod_cast hnat
    have hfac_kr : ((k - r).factorial : ℚ) = ((k : ℚ) - (r : ℚ)) * ((k - r - 1).factorial : ℚ) := by
      have hnat : (k - r).factorial = (k - r) * (k - r - 1).factorial := by
        cases h : k - r with
        | zero => omega
        | succ d => rw [Nat.factorial_succ]; simp
      have hcast : ((k - r).factorial : ℚ) = ((k - r : ℕ) : ℚ) * ((k - r - 1).factorial : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : r ≤ k)] at hcast
      exact hcast
    have hpow2 : (2 : ℚ) ^ (k - 1) = (2 : ℚ) ^ (k - r - 1) * (2 : ℚ) ^ r := by
      rw [← pow_add]; congr 1; omega
    have hkr_ne : ((k : ℚ) - (r : ℚ)) ≠ 0 := by
      have : (r : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : r < k)
      linarith
    have hfr_ne : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hfkr_ne : ((k - r).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - r)
    have hch_eq : (k.choose (k - r) : ℚ) =
        (k.factorial : ℚ) / (((k - r).factorial : ℚ) * (r.factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hfkr_ne hfr_ne)]; linarith
    push_cast
    rw [hch_eq, hfac_kr, hpow2]
    have hfkr1_ne : ((k - r - 1).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k - r - 1)
    field_simp
  have hprod_fall : ∏ j ∈ Finset.range s, ((k : ℚ) - (j : ℚ)) =
      (k.factorial : ℚ) / ((k - s).factorial : ℚ) := by
    have hnat : ∀ t : ℕ, t ≤ k → (∏ j ∈ Finset.range t, (k - j)) * (k - t).factorial = k.factorial := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t' ih =>
        intro ht'
        rw [Finset.prod_range_succ, mul_assoc]
        have hstep : (k - t') * (k - (t' + 1)).factorial = (k - t').factorial := by
          have : k - t' = (k - (t' + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
        rw [hstep]
        exact ih (by omega)
    have hq_nat : (∏ j ∈ Finset.range s, ((k : ℚ) - (j : ℚ))) * ((k - s).factorial : ℚ) =
        (k.factorial : ℚ) := by
      have hcast : ((∏ j ∈ Finset.range s, (k - j) : ℕ) : ℚ) * ((k - s).factorial : ℚ) =
          (k.factorial : ℚ) := by exact_mod_cast hnat s (by omega)
      rw [Nat.cast_prod] at hcast
      convert hcast using 2
      apply Finset.prod_congr rfl
      intro j hj
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]
    have hne : ((k - s).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - s)
    exact eq_div_of_mul_eq hne hq_nat
  have hprod_odd : ∏ j ∈ Finset.range (s - 1), (2 * (k : ℚ) - (2 * (j : ℚ) + 1)) =
      (Nat.doubleFactorial (2 * k - 1) : ℚ) / (Nat.doubleFactorial (2 * k - 2 * s + 1) : ℚ) := by
    have hnat : (∏ j ∈ Finset.range (s - 1), (2 * k - (2 * j + 1))) *
        Nat.doubleFactorial (2 * k - 2 * s + 1) = Nat.doubleFactorial (2 * k - 1) := by
      have hgen : ∀ m : ℕ, m < k →
          (∏ j ∈ Finset.range m, (2 * k - (2 * j + 1))) *
            Nat.doubleFactorial (2 * k - 2 * m - 1) = Nat.doubleFactorial (2 * k - 1) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m' ih =>
          intro hm'
          rw [Finset.prod_range_succ, mul_assoc]
          have heq1 : 2 * k - 2 * m' - 1 = (2 * k - 2 * (m' + 1) - 1) + 2 := by omega
          have heq2 : 2 * k - (2 * m' + 1) = (2 * k - 2 * (m' + 1) - 1) + 2 := by omega
          rw [heq2, ← Nat.doubleFactorial_add_two, ← heq1]
          exact ih (by omega)
      have := hgen (s - 1) (by omega)
      have heq : 2 * k - 2 * (s - 1) - 1 = 2 * k - 2 * s + 1 := by omega
      rwa [heq] at this
    have hq_nat : (∏ j ∈ Finset.range (s - 1), (2 * (k : ℚ) - (2 * (j : ℚ) + 1))) *
        (Nat.doubleFactorial (2 * k - 2 * s + 1) : ℚ) = (Nat.doubleFactorial (2 * k - 1) : ℚ) := by
      have hcast : ((∏ j ∈ Finset.range (s - 1), (2 * k - (2 * j + 1)) : ℕ) : ℚ) *
          (Nat.doubleFactorial (2 * k - 2 * s + 1) : ℚ) = (Nat.doubleFactorial (2 * k - 1) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_prod] at hcast
      convert hcast using 2
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega : 2 * j + 1 ≤ 2 * k)]
      push_cast; ring
    have hne : (Nat.doubleFactorial (2 * k - 2 * s + 1) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos (2 * k - 2 * s + 1)).ne'
    exact eq_div_of_mul_eq hne hq_nat
  have hpf := partial_fraction_poly s hs (k : ℚ)
  have hfall_ne : (∏ j ∈ Finset.range s, ((k : ℚ) - (j : ℚ))) ≠ 0 := by
    rw [hprod_fall]
    exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
      (by exact_mod_cast Nat.factorial_ne_zero (k - s))
  have hsum_val :
      (∑ r ∈ Finset.range s,
        ((Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r) *
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℚ) / (4 : ℚ) ^ (s - 1 - r)) /
        ((k : ℚ) - (r : ℚ))) =
      ((1 / (2 : ℚ) ^ (s - 1)) *
        ((Nat.doubleFactorial (2 * k - 1) : ℚ) / (Nat.doubleFactorial (2 * k - 2 * s + 1) : ℚ))) /
        ((k.factorial : ℚ) / ((k - s).factorial : ℚ)) := by
    rw [← hprod_fall, ← hprod_odd, ← hpf, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have hkr_ne : ((k : ℚ) - (r : ℚ)) ≠ 0 := by
      have : (r : ℚ) < (k : ℚ) := by exact_mod_cast (show r < k by have := Finset.mem_range.mp hr; omega)
      linarith
    have hmul_erase : ((k : ℚ) - (r : ℚ)) * ∏ j ∈ (Finset.range s).erase r, ((k : ℚ) - (j : ℚ)) =
        ∏ j ∈ Finset.range s, ((k : ℚ) - (j : ℚ)) :=
      Finset.mul_prod_erase (Finset.range s) (fun j => (k : ℚ) - (j : ℚ)) hr
    rw [← hmul_erase]
    have herase_ne : (∏ j ∈ (Finset.range s).erase r, ((k : ℚ) - (j : ℚ))) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul_erase; exact hfall_ne hmul_erase.symm
    field_simp
  have hlhs_eq :
      (∑ r ∈ Finset.range s,
        ((k.choose (k - r) * (k - r - 1).factorial * 2 ^ (k - r - 1) *
            Nat.doubleFactorial (2 * r - 1) : ℕ) : ℚ) *
        ((2 * ((k : ℚ) - 2 * s + 1) /
          ((Nat.doubleFactorial (2 * s - 1) : ℚ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℚ))) *
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℚ) / 4 ^ (s - 1 - r)))) =
      ((k.factorial : ℚ) * (2 : ℚ) ^ (k - 1) *
        (2 * ((k : ℚ) - 2 * s + 1) /
          ((Nat.doubleFactorial (2 * s - 1) : ℚ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℚ)))) *
      (∑ r ∈ Finset.range s,
        ((Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r) *
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℚ) / (4 : ℚ) ^ (s - 1 - r)) /
        ((k : ℚ) - (r : ℚ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hN_eq r hr]
    ring
  rw [hlhs_eq, hsum_val]
  have h2pow : (2 : ℚ) ^ (k - 1) = (2 : ℚ) ^ (k - s) * (2 : ℚ) ^ (s - 1) := by
    rw [← pow_add]; congr 1; omega
  have hdf_s : (Nat.doubleFactorial (2 * s - 1) : ℚ) =
      (2 * (s : ℚ) - 1) * (Nat.doubleFactorial (2 * (s - 1) - 1) : ℚ) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have := doubleFactorial_odd_succ s'
    rw [Nat.succ_sub_one]
    push_cast at this ⊢
    linarith
  have hdf_ks : (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℚ) =
      (2 * (k : ℚ) - 2 * (s : ℚ) + 1) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℚ) := by
    have heq1 : 2 * k - 2 * (s - 1) - 1 = (2 * k - 2 * s - 1) + 2 := by omega
    rw [heq1, Nat.doubleFactorial_add_two]
    have hcast : (((2 * k - 2 * s - 1) + 2 : ℕ) : ℚ) = 2 * (k : ℚ) - 2 * (s : ℚ) + 1 := by
      have : (2 * k - 2 * s - 1) + 2 + 2 * s = 2 * k + 1 := by omega
      have hq' : (((2 * k - 2 * s - 1) + 2 : ℕ) : ℚ) + 2 * (s : ℚ) = 2 * (k : ℚ) + 1 := by
        exact_mod_cast this
      linarith
    rw [Nat.cast_mul, hcast]
  have heq_ks2 : 2 * k - 2 * s + 1 = 2 * k - 2 * (s - 1) - 1 := by omega
  rw [heq_ks2, hdf_ks, h2pow]
  have hne1 : (Nat.doubleFactorial (2 * s - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hne2 : (Nat.doubleFactorial (2 * (s - 1) - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hne3 : (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hne4 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hne5 : ((k - s).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - s)
  have hne6 : (2 * (k : ℚ) - 2 * (s : ℚ) + 1) ≠ 0 := by
    have h1 : (2 * s : ℚ) ≤ (k : ℚ) := by exact_mod_cast hsk
    have h2 : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    linarith
  have hne7 : (2 * (s : ℚ) - 1) ≠ 0 := by
    have h2 : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    linarith
  rw [hdf_s] at hne1 ⊢
  set A : ℚ := 2 * (k : ℚ) - 2 * (s : ℚ) + 1
  set B : ℚ := 2 * (s : ℚ) - 1
  have hAB : 2 * ((k : ℚ) - 2 * (s : ℚ) + 1) = A - B := by dsimp only [A, B]; ring
  rw [hAB]
  field_simp

private lemma permCongr_mul_eq {α β : Type*} (e : α ≃ β) (σ τ : Equiv.Perm α) :
    e.permCongr (σ * τ) = e.permCongr σ * e.permCongr τ :=
  Equiv.ext fun x => by simp [Equiv.permCongr_apply]

private lemma permCongr_pow_eq {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (n : ℕ) :
    e.permCongr (π ^ n) = (e.permCongr π) ^ n := by
  induction n with
  | zero => exact Equiv.ext fun x => by simp [Equiv.permCongr_apply]
  | succ n ih => rw [pow_succ, pow_succ, permCongr_mul_eq, ih]

private lemma max_sup_cycleType_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (π : Equiv.Perm α) :
    max (e.permCongr π).cycleType.sup 1 = max π.cycleType.sup 1 := by
  have horb_eq : ∀ x : α, (orbit (e.permCongr π) (e x)).card = (orbit π x).card := by
    intro x
    have hset : orbit (e.permCongr π) (e x) = (orbit π x).map e.toEmbedding := by
      ext y
      simp only [mem_orbit, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hsc
        obtain ⟨n, hn⟩ := sameCycle_exists_nat_pow hsc
        refine ⟨(π ^ n) x, ⟨(n : ℤ), by rw [zpow_natCast]⟩, ?_⟩
        rw [← hn, ← permCongr_pow_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      · rintro ⟨z, hsc', rfl⟩
        obtain ⟨n, rfl⟩ := sameCycle_exists_nat_pow hsc'
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast, ← permCongr_pow_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [hset, Finset.card_map]
  apply le_antisymm
  · apply max_sup_cycleType_le (le_max_right _ _)
    intro y
    rw [← e.apply_symm_apply y, horb_eq]
    exact orbit_card_le_max_sup_cycleType π (e.symm y)
  · apply max_sup_cycleType_le (le_max_right _ _)
    intro x
    rw [← horb_eq x]
    exact orbit_card_le_max_sup_cycleType (e.permCongr π) (e x)

private lemma part2_row_sum (t k : ℕ) (ht : 3 ≤ t) (hk : 2 * t ≤ k)
    (σ : Equiv.Perm (Fin (2 * k))) (hσ : IsPerfectMatching σ) :
    (∑ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
      ∑ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s,
        if k - max ((σ * τ).cycleType.sup) 1 = r then
          (2 * ((k : ℝ) - 2 * s + 1) /
            ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
          ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))
        else 0) =
    (Nat.doubleFactorial (2 * k - 1) : ℝ) /
      ((Nat.doubleFactorial (2 * t - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * t - 1) : ℝ)) - 1 := by
  let M := Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching τ)
  let W : ℕ → ℕ → ℝ := fun s r =>
    (2 * ((k : ℝ) - 2 * s + 1) /
      ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
    ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))
  have hswap :
      (∑ τ ∈ M, ∑ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s,
        if k - max ((σ * τ).cycleType.sup) 1 = r then W s r else 0) =
      ∑ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s,
        ((M.filter fun τ => k - max ((σ * τ).cycleType.sup) 1 = r).card : ℝ) * W s r := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  obtain ⟨e, he⟩ := exists_conj_flip k (Fin (2 * k)) σ (by simp) hσ
  have he_perm : e.permCongr σ = flip k := Equiv.ext fun p => by
    simp only [Equiv.permCongr_apply]
    have := he (e.symm p)
    simpa using this
  have he_symm_perm : e.symm.permCongr (flip k) = σ := Equiv.ext fun x => by
    rw [← he_perm, Equiv.permCongr_apply, Equiv.permCongr_apply]
    simp
  have hfiber_eq : ∀ r : ℕ,
      (M.filter fun τ => k - max ((σ * τ).cycleType.sup) 1 = r).card =
      (Finset.univ.filter fun τ' : Equiv.Perm (Fin k × Fin 2) =>
        IsFPFInv τ' ∧ k - max ((flip k * τ').cycleType.sup) 1 = r).card := by
    intro r
    refine Finset.card_bij (fun τ _ => e.permCongr τ) ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨hτM, hτr⟩ := Finset.mem_filter.mp hτ
      have hτfpf : IsFPFInv τ := (Finset.mem_filter.mp hτM).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · refine ⟨by rw [← permCongr_mul_eq, hτfpf.1]; exact Equiv.ext fun p => by simp [Equiv.permCongr_apply],
          fun p h => hτfpf.2 (e.symm p) (e.injective (by simpa [Equiv.permCongr_apply] using h))⟩
      · have hmul : flip k * e.permCongr τ = e.permCongr (σ * τ) := by
          rw [← he_perm, permCongr_mul_eq]
        rw [hmul, max_sup_cycleType_permCongr]
        exact hτr
    · intro τ1 _ τ2 _ h; exact e.permCongr.injective h
    · intro τ' hτ'
      obtain ⟨hτ'fpf, hτ'r⟩ := (Finset.mem_filter.mp hτ').2
      refine ⟨e.symm.permCongr τ', ?_, Equiv.ext fun p => by simp [Equiv.permCongr_apply]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine ⟨by rw [← permCongr_mul_eq, hτ'fpf.1]; exact Equiv.ext fun x => by simp [Equiv.permCongr_apply],
          fun x h => hτ'fpf.2 (e x) (e.symm.injective (by simpa [Equiv.permCongr_apply] using h))⟩
      · have hmul : σ * e.symm.permCongr τ' = e.symm.permCongr (flip k * τ') := by
          rw [← he_symm_perm, permCongr_mul_eq]
        rw [hmul, max_sup_cycleType_permCongr]
        exact hτ'r
  let f : ℕ → ℝ := fun s =>
    (Nat.doubleFactorial (2 * k - 1) : ℝ) /
      ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ))
  have hterm : ∀ s ∈ Finset.Icc 1 t,
      (∑ r ∈ Finset.range s,
        ((M.filter fun τ => k - max ((σ * τ).cycleType.sup) 1 = r).card : ℝ) * W s r) =
      f s - f (s - 1) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hcongr : (∑ r ∈ Finset.range s,
        ((M.filter fun τ => k - max ((σ * τ).cycleType.sup) 1 = r).card : ℝ) * W s r) =
      ∑ r ∈ Finset.range s,
        ((k.choose (k - r) * (k - r - 1).factorial * 2 ^ (k - r - 1) *
            Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) * W s r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrs := Finset.mem_range.mp hr
      rw [hfiber_eq r, card_fpf_with_long_cycle k r (by omega) (by omega)]
    rw [hcongr]
    exact term_telescope k s hs.1 (by omega)
  rw [Finset.sum_congr rfl hterm]
  have htele : ∑ s ∈ Finset.Icc 1 t, (f s - f (s - 1)) = f t - f 0 := by
    have hIcc : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, h⟩ => by omega⟩
    rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_sub f t
  rw [htele]
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    have hpos : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos (2 * k - 1)).ne'
    simp [Nat.doubleFactorial, hpos]
  rw [hf0]

theorem h1_proof : OMA.R_arxiv_2110_02175_R1_H4_R1.H1 := by
  intro t k ht hk
  refine ⟨fun σ hσ τ hτ hint => ?_, fun σ hσ => ?_⟩
  · exact part1_vanishing t k ht hk σ τ (Finset.mem_filter.mp hσ).2 (Finset.mem_filter.mp hτ).2 hint
  · exact part2_row_sum t k ht hk σ (Finset.mem_filter.mp hσ).2

end

end Arxiv2110H4R1H1Proof

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1_H4_R1.H1 :=
  Arxiv2110H4R1H1Proof.h1_proof
