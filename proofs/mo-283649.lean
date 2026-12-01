import OMAStatements.S_mo_283649
import Mathlib.Data.Finsupp.SMul
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

namespace MO283649Proof

open OMA.S_mo_283649

private lemma path_comp_length {V : Type} {Arrow : V → V → Type} :
    ∀ {u v w : V} (p : Path Arrow u v) (q : Path Arrow v w),
      (p.comp q).length = p.length + q.length
  | _, _, _, .nil _, q => by simp [Path.comp, Path.length]
  | _, _, _, .cons a p, q => by
      simp [Path.comp, Path.length, path_comp_length p q]
      omega

private lemma path_comp_assoc {V : Type} {Arrow : V → V → Type} :
    ∀ {u v w t : V} (p : Path Arrow u v) (q : Path Arrow v w) (r : Path Arrow w t),
      (p.comp q).comp r = p.comp (q.comp r)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons a p, q, r => congrArg (Path.cons a) (path_comp_assoc p q r)

private lemma path_eq_nil_of_length_zero {V : Type} {Arrow : V → V → Type} :
    ∀ {u v : V} (p : Path Arrow u v), p.length = 0 → (⟨u, v, p⟩ : AnyPath Arrow) = ⟨u, u, .nil u⟩
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ p, h => by simp [Path.length] at h

private lemma pathMul_zero_left {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (g : PathAlg K Arrow) : pathMul 0 g = 0 := by
  simp [pathMul]

private lemma pathMul_zero_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f : PathAlg K Arrow) : pathMul f 0 = 0 := by
  simp [pathMul]

private lemma pathMul_single_single {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (p q : AnyPath Arrow) (a b : K) :
    pathMul (Finsupp.single p a) (Finsupp.single q b) =
      letI := Classical.decEq V
      if h : p.2.1 = q.1 then
        Finsupp.single ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ (a * b)
      else 0 := by
  classical
  unfold pathMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    split_ifs <;> simp
  · simp

private lemma pathMul_add_left {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f₁ f₂ g : PathAlg K Arrow) :
    pathMul (f₁ + f₂) g = pathMul f₁ g + pathMul f₂ g := by
  classical
  unfold pathMul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p a₁ a₂
    rw [← Finsupp.sum_add]
    congr 1; ext q b
    split_ifs
    · rw [add_mul, Finsupp.single_add]
    · simp

private lemma pathMul_add_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g₁ g₂ : PathAlg K Arrow) :
    pathMul f (g₁ + g₂) = pathMul f g₁ + pathMul f g₂ := by
  classical
  unfold pathMul
  rw [← Finsupp.sum_add]
  congr 1; ext p a
  rw [Finsupp.sum_add_index']
  · intro q; split_ifs <;> simp
  · intro q b₁ b₂
    split_ifs
    · rw [mul_add, Finsupp.single_add]
    · simp

private lemma pathMul_smul_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (c : K) (f g : PathAlg K Arrow) :
    pathMul f (c • g) = c • pathMul f g := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [pathMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => simp [pathMul_add_left, smul_add, ih₁, ih₂]
  | single p a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [pathMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [smul_add, pathMul_add_right, ih₁, ih₂]
    | single q b =>
      rw [Finsupp.smul_single, pathMul_single_single, pathMul_single_single]
      split_ifs
      · rw [Finsupp.smul_single]; congr 1; ring
      · simp

private lemma pathMul_sum_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    {ι : Type*} (s : Finset ι) (f : PathAlg K Arrow) (g : ι → PathAlg K Arrow) :
    pathMul f (∑ i ∈ s, g i) = ∑ i ∈ s, pathMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pathMul_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pathMul_add_right, ih]

/-- Positive powers `z^(m+1)` in the non-unital algebra `KQ`. -/
private noncomputable def pathPow {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (z : PathAlg K Arrow) : ℕ → PathAlg K Arrow
  | 0 => z
  | n + 1 => pathMul z (pathPow z n)

/-- Support paths of `pathMul f g` come from composable pairs in `f.support × g.support`. -/
private lemma mem_support_pathMul {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    {f g : PathAlg K Arrow} {w : AnyPath Arrow} (hw : w ∈ (pathMul f g).support) :
    ∃ p ∈ f.support, ∃ q ∈ g.support, ∃ h : p.2.1 = q.1,
      w = ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ := by
  classical
  have hne : pathMul f g w ≠ 0 := Finsupp.mem_support_iff.mp hw
  unfold pathMul at hne
  rw [Finsupp.sum_apply] at hne
  have hexp : ∃ p ∈ f.support,
      (g.sum fun q b => if h : p.2.1 = q.1 then
        Finsupp.single ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ (f p * b) else 0) w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  rcases hexp with ⟨p, hp, hne2⟩
  rw [Finsupp.sum_apply] at hne2
  have hexq : ∃ q ∈ g.support,
      (if h : p.2.1 = q.1 then
        Finsupp.single ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ (f p * g q) else (0 : PathAlg K Arrow)) w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne2 (Finset.sum_eq_zero hall)
  rcases hexq with ⟨q, hq, hne3⟩
  by_cases h : p.2.1 = q.1
  · rw [dif_pos h] at hne3
    have hweq : (⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ : AnyPath Arrow) = w := by
      by_contra hne_w
      exact hne3 (Finsupp.single_eq_of_ne (Ne.symm hne_w))
    exact ⟨p, hp, q, hq, h, hweq.symm⟩
  · rw [dif_neg h] at hne3
    exact absurd rfl hne3

/-- Every path in the support of an element of `InArrowIdeal` has length ≥ 1. -/
private lemma length_pos_of_inArrowIdeal {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    {x : PathAlg K Arrow} (hx : InArrowIdeal x) :
    ∀ p ∈ x.support, 1 ≤ p.2.2.length := by
  classical
  induction hx with
  | of_arrow a =>
    intro p hp
    have := Finsupp.support_single_subset hp
    rw [Finset.mem_singleton] at this
    subst this
    simp [Path.length]
  | zero => intro p hp; simp at hp
  | add _ _ ih₁ ih₂ =>
    intro p hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
    · exact ih₁ p h1
    · exact ih₂ p h2
  | neg _ ih =>
    intro p hp
    rw [Finsupp.support_neg] at hp
    exact ih p hp
  | mul_left r _ ih =>
    intro w hw
    rcases mem_support_pathMul hw with ⟨p, _, q, hq, h, rfl⟩
    rcases p with ⟨u₁, v₁, p⟩
    rcases q with ⟨u₂, v₂, q⟩
    dsimp only at h
    subst u₂
    have hlen := ih ⟨v₁, v₂, q⟩ hq
    dsimp only [Path.castStart] at hlen ⊢
    rw [path_comp_length]
    omega
  | mul_right r _ ih =>
    intro w hw
    rcases mem_support_pathMul hw with ⟨p, hp, q, _, h, rfl⟩
    rcases p with ⟨u₁, v₁, p⟩
    rcases q with ⟨u₂, v₂, q⟩
    dsimp only at h
    subst u₂
    have hlen := ih ⟨u₁, v₁, p⟩ hp
    dsimp only [Path.castStart] at hlen ⊢
    rw [path_comp_length]
    omega

/-- Any element whose support consists solely of paths of length ≥ 1 lies in `InArrowIdeal`. -/
private lemma inArrowIdeal_of_length_pos {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (x : PathAlg K Arrow) (hx : ∀ p ∈ x.support, 1 ≤ p.2.2.length) :
    InArrowIdeal x := by
  classical
  have hsingle : ∀ (p : AnyPath Arrow) (c : K), 1 ≤ p.2.2.length →
      InArrowIdeal (Finsupp.single p c) := by
    intro ⟨u, v, p⟩ c hlen
    cases p with
    | nil _ => simp [Path.length] at hlen
    | @cons _ w _ a p' =>
      have heq : Finsupp.single (⟨u, v, Path.cons a p'⟩ : AnyPath Arrow) c =
          pathMul (pathMul (Finsupp.single ⟨u, u, .nil u⟩ c)
            (Finsupp.single ⟨u, w, Path.cons a (.nil w)⟩ 1))
            (Finsupp.single ⟨w, v, p'⟩ 1) := by
        rw [pathMul_single_single]
        simp only [↓reduceDIte, mul_one, Path.castStart, Path.comp]
        rw [pathMul_single_single]
        simp [Path.castStart, Path.comp]
      rw [heq]
      exact InArrowIdeal.mul_right _ (InArrowIdeal.mul_left _ (InArrowIdeal.of_arrow a))
  have hsum : ∀ (S : Finset (AnyPath Arrow)),
      (∀ p ∈ S, 1 ≤ p.2.2.length) →
      InArrowIdeal (∑ p ∈ S, Finsupp.single p (x p)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [InArrowIdeal.zero]
    | @insert a S' ha ih =>
      intro hS
      rw [Finset.sum_insert ha]
      exact InArrowIdeal.add (hsingle a (x a) (hS a (Finset.mem_insert_self a S')))
        (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))
  have hx_eq : x = ∑ p ∈ x.support, Finsupp.single p (x p) := by
    ext p
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ x.support
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; exact Finsupp.single_eq_of_ne hqp.symm
      · intro hnot; exact absurd hp hnot
    · rw [Finsupp.notMem_support_iff.mp hp, Finset.sum_eq_zero]
      intro q hq
      have hqp : p ≠ q := fun h => hp (h ▸ hq)
      exact Finsupp.single_eq_of_ne hqp
  rw [hx_eq]
  exact hsum x.support hx

/-- A path in the support of `pathPow z m` visits `m + 2` vertices in the vertex set of `z`
linked by positive-length paths. -/
private lemma pathPow_chain {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    {z : PathAlg K Arrow} (hz : ∀ p ∈ z.support, 1 ≤ p.2.2.length)
    (S : Finset V) (hS : ∀ p ∈ z.support, p.1 ∈ S ∧ p.2.1 ∈ S) :
    ∀ (m : ℕ) (w : AnyPath Arrow), w ∈ (pathPow z m).support →
      ∃ (verts : Fin (m + 2) → V),
        verts 0 = w.1 ∧ verts (Fin.last (m + 1)) = w.2.1 ∧
        (∀ i : Fin (m + 2), verts i ∈ S) ∧
        ∀ i : Fin (m + 1), ∃ p : Path Arrow (verts i.castSucc) (verts i.succ), 1 ≤ p.length := by
  intro m
  induction m with
  | zero =>
    intro w hw
    have hwS := hS w hw
    have hwlen := hz w hw
    refine ⟨fun i => if i = 0 then w.1 else w.2.1, rfl, by simp, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · simp [hi, hwS.1]
      · simp [hi, hwS.2]
    · intro i
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simpa using ⟨w.2.2, hwlen⟩
  | succ m ih =>
    intro w hw
    rcases mem_support_pathMul hw with ⟨p, hp, q, hq, heq, rfl⟩
    rcases ih q hq with ⟨verts, hv0, hvlast, hvS, hvstep⟩
    have hpS := hS p hp
    have hplen := hz p hp
    let verts' : Fin (m + 3) → V := fun i =>
      if h : (i : ℕ) = 0 then p.1 else verts ⟨i - 1, by omega⟩
    refine ⟨verts', by simp [verts'], ?_, ?_, ?_⟩
    · have hlast : ((Fin.last (m + 2) : Fin (m + 3)) : ℕ) ≠ 0 := by simp
      simp only [verts', dif_neg hlast]
      have hidx : (⟨(Fin.last (m + 2) : Fin (m + 3)) - 1, by simp⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
        ext; simp
      rw [hidx, hvlast]
    · intro i
      by_cases hi : (i : ℕ) = 0
      · simp only [verts', dif_pos hi]; exact hpS.1
      · simp only [verts', dif_neg hi]
        exact hvS _
    · intro i
      by_cases hi : (i : ℕ) = 0
      · have h0 : (i.castSucc : ℕ) = 0 := hi
        have h1 : (i.succ : ℕ) ≠ 0 := by simp
        have hv1 : verts' i.castSucc = p.1 := by simp only [verts', dif_pos h0]
        have hv2 : verts' i.succ = p.2.1 := by
          simp only [verts', dif_neg h1]
          have hidx : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (m + 2)) = 0 := by ext; simp [hi]
          rw [hidx, hv0, heq]
        rw [hv1, hv2]
        exact ⟨p.2.2, hplen⟩
      · have h0 : (i.castSucc : ℕ) ≠ 0 := hi
        have h1 : (i.succ : ℕ) ≠ 0 := by simp
        let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
        have hv1 : verts' i.castSucc = verts j.castSucc := by
          simp only [verts', dif_neg h0]
          congr 1
        have hv2 : verts' i.succ = verts j.succ := by
          simp only [verts', dif_neg h1]
          congr 1; ext; simp [j]; omega
        rw [hv1, hv2]
        exact hvstep j

/-- Composing a chain of positive-length paths from index `a` to index `b > a` gives a positive-length path. -/
private lemma chain_path_pos {V : Type} {Arrow : V → V → Type} {n : ℕ}
    (verts : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, ∃ p : Path Arrow (verts i.castSucc) (verts i.succ), 1 ≤ p.length) :
    ∀ (d : ℕ) (a : ℕ) (ha : a + d + 1 ≤ n),
      ∃ p : Path Arrow (verts ⟨a, by omega⟩) (verts ⟨a + d + 1, by omega⟩), 1 ≤ p.length := by
  intro d
  induction d with
  | zero =>
    intro a ha
    exact hstep ⟨a, by omega⟩
  | succ d ih =>
    intro a ha
    rcases ih a (by omega) with ⟨p₁, hp₁⟩
    rcases hstep ⟨a + d + 1, by omega⟩ with ⟨p₂, hp₂⟩
    refine ⟨p₁.comp p₂, ?_⟩
    rw [path_comp_length]
    omega

/-- In an acyclic quiver, every element supported on positive-length paths is nilpotent. -/
private lemma pathPow_eq_zero_of_acyclic {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (hacyc : Acyclic Arrow) {z : PathAlg K Arrow}
    (hz : ∀ p ∈ z.support, 1 ≤ p.2.2.length) :
    ∃ N : ℕ, pathPow z N = 0 := by
  classical
  have hcycle : ∀ {u v : V} (p : Path Arrow u v), u = v → p.length = 0 := by
    intro u v p h; subst h; exact hacyc u p
  let S : Finset V := z.support.biUnion fun p => {p.1, p.2.1}
  have hS : ∀ p ∈ z.support, p.1 ∈ S ∧ p.2.1 ∈ S := by
    intro p hp
    constructor
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
  refine ⟨S.card, ?_⟩
  by_contra hne
  have hsup : (pathPow z S.card).support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  rcases hsup with ⟨w, hw⟩
  rcases pathPow_chain hz S hS S.card w hw with ⟨verts, _, _, hvS, hvstep⟩
  have hcard : S.card < (Finset.univ : Finset (Fin (S.card + 2))).card := by
    simp
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun i _ => hvS i)
    with ⟨i, _, j, _, hij, hveq⟩
  have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij)
  rcases hlt_or with hlt | hgt
  · rcases chain_path_pos verts hvstep (j.val - i.val - 1) i.val (by omega) with ⟨p, hplen⟩
    have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin (S.card + 2)) = j := by
      ext; simp; omega
    have hi_eq : (⟨i.val, by omega⟩ : Fin (S.card + 2)) = i := by ext; rfl
    have h0 : p.length = 0 := hcycle p (by rw [hi_eq, hj_eq, hveq])
    omega
  · rcases chain_path_pos verts hvstep (i.val - j.val - 1) j.val (by omega) with ⟨p, hplen⟩
    have hi_eq : (⟨j.val + (i.val - j.val - 1) + 1, by omega⟩ : Fin (S.card + 2)) = i := by
      ext; simp; omega
    have hj_eq : (⟨j.val, by omega⟩ : Fin (S.card + 2)) = j := by ext; rfl
    have h0 : p.length = 0 := hcycle p (by rw [hj_eq, hi_eq, hveq.symm])
    omega

/-- Coefficient of a trivial path `nil v` in `pathMul f g` is `f (nil v) * g (nil v)`. -/
private lemma pathMul_apply_nil {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g : PathAlg K Arrow) (v : V) :
    pathMul f g ⟨v, v, .nil v⟩ = f ⟨v, v, .nil v⟩ * g ⟨v, v, .nil v⟩ := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [pathMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => simp [pathMul_add_left, add_mul, ih₁, ih₂]
  | single p a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [pathMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [pathMul_add_right, mul_add, ih₁, ih₂]
    | single q b =>
      rw [pathMul_single_single]
      rcases p with ⟨u₁, v₁, p⟩
      rcases q with ⟨u₂, v₂, q⟩
      by_cases h1 : v₁ = u₂
      · subst u₂
        rw [dif_pos rfl]
        dsimp only [Path.castStart]
        by_cases hnil : (⟨u₁, v₂, p.comp q⟩ : AnyPath Arrow) = ⟨v, v, .nil v⟩
        · have hu₁ : u₁ = v := congrArg Sigma.fst hnil
          subst u₁
          have hv₂ : v₂ = v := congrArg (fun x : AnyPath Arrow => x.2.1) hnil
          subst v₂
          have hlen : (p.comp q).length = 0 := by
            have := congrArg (fun x : AnyPath Arrow => x.2.2.length) hnil
            simpa [Path.length] using this
          rw [path_comp_length] at hlen
          have hp0 : p.length = 0 := by omega
          have hq0 : q.length = 0 := by omega
          have hp_eq := path_eq_nil_of_length_zero p hp0
          have hv₁ : v₁ = v := congrArg (fun x : AnyPath Arrow => x.2.1) hp_eq
          subst v₁
          have hq_eq := path_eq_nil_of_length_zero q hq0
          rw [hnil, hp_eq, hq_eq]
          simp
        · rw [Finsupp.single_eq_of_ne (Ne.symm hnil)]
          by_cases hp : (⟨u₁, v₁, p⟩ : AnyPath Arrow) = ⟨v, v, .nil v⟩
          · by_cases hq : (⟨v₁, v₂, q⟩ : AnyPath Arrow) = ⟨v, v, .nil v⟩
            · exfalso
              have hu₁ : u₁ = v := congrArg Sigma.fst hp
              have hv₁ : v₁ = v := congrArg (fun x : AnyPath Arrow => x.2.1) hp
              have hv₂ : v₂ = v := congrArg (fun x : AnyPath Arrow => x.2.1) hq
              subst u₁; subst v₁; subst v₂
              have hp' : p = .nil v := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hp).2)).2
              have hq' : q = .nil v := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hq).2)).2
              subst hp'; subst hq'
              exact hnil rfl
            · rw [Finsupp.single_eq_of_ne (Ne.symm hq), mul_zero]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hp), zero_mul]
      · rw [dif_neg h1, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hp : (⟨u₁, v₁, p⟩ : AnyPath Arrow) = ⟨v, v, .nil v⟩
        · by_cases hq : (⟨u₂, v₂, q⟩ : AnyPath Arrow) = ⟨v, v, .nil v⟩
          · exfalso
            have hv₁ : v₁ = v := congrArg (fun x : AnyPath Arrow => x.2.1) hp
            have hu₂ : u₂ = v := congrArg Sigma.fst hq
            exact h1 (hv₁.trans hu₂.symm)
          · rw [Finsupp.single_eq_of_ne (Ne.symm hq), mul_zero]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hp), zero_mul]

end MO283649Proof

open OMA.S_mo_283649 MO283649Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283649.main := by
  classical
  intro K _ V Arrow hacyc x
  constructor
  · intro hrad
    apply inArrowIdeal_of_length_pos
    intro ⟨u, v, p⟩ hp
    by_contra hlt
    dsimp only at hlt
    have hp0 : p.length = 0 := by omega
    have hpeq := path_eq_nil_of_length_zero p hp0
    rw [hpeq] at hp
    set c : K := x ⟨u, u, .nil u⟩
    have hc : c ≠ 0 := Finsupp.mem_support_iff.mp hp
    rcases hrad 0 (Finsupp.single ⟨u, u, .nil u⟩ (-c⁻¹)) with ⟨y, hy⟩
    have hz : ((0 : ℤ) • x + pathMul (Finsupp.single ⟨u, u, .nil u⟩ (-c⁻¹)) x) ⟨u, u, .nil u⟩ = -1 := by
      rw [zero_smul, zero_add, pathMul_apply_nil, Finsupp.single_eq_same]
      simp [c, inv_mul_cancel₀ hc]
    have hval := congrArg (fun f : PathAlg K Arrow => f ⟨u, u, .nil u⟩) hy
    rw [Finsupp.add_apply, Finsupp.add_apply, pathMul_apply_nil, hz, Finsupp.coe_zero, Pi.zero_apply] at hval
    have hneg : (-1 : K) = 0 := by linear_combination hval
    exact neg_ne_zero.mpr one_ne_zero hneg
  · intro harrow n r
    have hlen_x : ∀ p ∈ x.support, 1 ≤ p.2.2.length := length_pos_of_inArrowIdeal harrow
    set z : PathAlg K Arrow := n • x + pathMul r x
    have hlen_z : ∀ p ∈ z.support, 1 ≤ p.2.2.length := by
      intro w hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
      · have hmem : w ∈ x.support := by
          rw [Finsupp.mem_support_iff] at h1 ⊢
          intro h0
          apply h1
          rw [Finsupp.smul_apply, h0, smul_zero]
        exact hlen_x w hmem
      · exact length_pos_of_inArrowIdeal (InArrowIdeal.mul_left r harrow) w h2
    rcases pathPow_eq_zero_of_acyclic hacyc hlen_z with ⟨N, hN⟩
    refine ⟨∑ k ∈ Finset.range N, (-1 : K) ^ (k + 1) • pathPow z k, ?_⟩
    rw [pathMul_sum_right]
    have hshift : ∑ k ∈ Finset.range N, pathMul z ((-1 : K) ^ (k + 1) • pathPow z k) =
        ∑ k ∈ Finset.range N, (-1 : K) ^ (k + 1) • pathPow z (k + 1) := by
      congr 1; ext k
      rw [pathMul_smul_right]; rfl
    rw [hshift]
    have htel : ∀ M : ℕ,
        z + (∑ k ∈ Finset.range M, (-1 : K) ^ (k + 1) • pathPow z k) +
          (∑ k ∈ Finset.range M, (-1 : K) ^ (k + 1) • pathPow z (k + 1)) =
          (-1 : K) ^ M • pathPow z M := by
      intro M
      induction M with
      | zero => simp [pathPow]
      | succ M ihM =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hrearr :
            z + (∑ k ∈ Finset.range M, (-1 : K) ^ (k + 1) • pathPow z k + (-1 : K) ^ (M + 1) • pathPow z M) +
              (∑ k ∈ Finset.range M, (-1 : K) ^ (k + 1) • pathPow z (k + 1) + (-1 : K) ^ (M + 1) • pathPow z (M + 1)) =
            (z + ∑ k ∈ Finset.range M, (-1 : K) ^ (k + 1) • pathPow z k +
              ∑ k ∈ Finset.range M, (-1 : K) ^ (k + 1) • pathPow z (k + 1)) +
            ((-1 : K) ^ (M + 1) • pathPow z M + (-1 : K) ^ (M + 1) • pathPow z (M + 1)) := by
          abel
        rw [hrearr, ihM, ← add_assoc, ← add_smul]
        have hzero : (-1 : K) ^ M + (-1 : K) ^ (M + 1) = 0 := by
          rw [pow_succ]; ring
        rw [hzero, zero_smul, zero_add]
    rw [htel N, hN, smul_zero]
