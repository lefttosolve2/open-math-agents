import OMAStatements.S_mo_283649
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace OMA.P_mo_283649

open OMA.S_mo_283649

private lemma path_length_castStart {V : Type} {Arrow : V → V → Type} {u₁ u₂ v : V}
    (h : u₁ = u₂) (p : Path Arrow u₂ v) : (p.castStart h).length = p.length := by
  cases h; rfl

private lemma path_length_comp {V : Type} {Arrow : V → V → Type} {u w v : V}
    (p : Path Arrow u w) (q : Path Arrow w v) :
    (p.comp q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Path.comp, Path.length]
  | cons a p ih => simp [Path.comp, Path.length, ih]; omega

private lemma path_comp_nil {V : Type} {Arrow : V → V → Type} {u v : V}
    (p : Path Arrow u v) : p.comp (Path.nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons a p ih => simp [Path.comp, ih]

private lemma path_comp_assoc {V : Type} {Arrow : V → V → Type} {u w x v : V}
    (p : Path Arrow u w) (q : Path Arrow w x) (r : Path Arrow x v) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  induction p with
  | nil _ => rfl
  | cons a p ih => simp [Path.comp, ih]

private lemma path_castStart_comp {V : Type} {Arrow : V → V → Type} {u₁ u₂ w v : V}
    (h : u₁ = u₂) (p : Path Arrow u₂ w) (q : Path Arrow w v) :
    (p.castStart h).comp q = (p.comp q).castStart h := by
  cases h; rfl

private lemma path_comp_castStart {V : Type} {Arrow : V → V → Type} {u w₁ w₂ v : V}
    (h : w₁ = w₂) (p : Path Arrow u w₁) (q : Path Arrow w₂ v) :
    p.comp (q.castStart h) = p.comp (q.castStart h) := rfl

private lemma pathMul_zero_left {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (g : PathAlg K Arrow) : pathMul (0 : PathAlg K Arrow) g = 0 := by
  simp [pathMul]

private lemma pathMul_zero_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f : PathAlg K Arrow) : pathMul f (0 : PathAlg K Arrow) = 0 := by
  simp [pathMul]

private lemma pathMul_add_left {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f₁ f₂ g : PathAlg K Arrow) : pathMul (f₁ + f₂) g = pathMul f₁ g + pathMul f₂ g := by
  unfold pathMul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p a b
    rw [← Finsupp.sum_add]
    congr 1; ext q c
    split_ifs <;> simp [add_mul, Finsupp.single_add]

private lemma pathMul_add_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g₁ g₂ : PathAlg K Arrow) : pathMul f (g₁ + g₂) = pathMul f g₁ + pathMul f g₂ := by
  unfold pathMul
  rw [← Finsupp.sum_add]
  congr 1; ext p a
  rw [Finsupp.sum_add_index']
  · intro q; split_ifs <;> simp
  · intro q b c; split_ifs <;> simp [mul_add, Finsupp.single_add]

private lemma pathMul_neg_left {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g : PathAlg K Arrow) : pathMul (-f) g = -pathMul f g := by
  have h : pathMul (-f) g + pathMul f g = 0 := by
    rw [← pathMul_add_left, neg_add_cancel, pathMul_zero_left]
  exact eq_neg_of_add_eq_zero_left h

private lemma pathMul_neg_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g : PathAlg K Arrow) : pathMul f (-g) = -pathMul f g := by
  have h : pathMul f (-g) + pathMul f g = 0 := by
    rw [← pathMul_add_right, neg_add_cancel, pathMul_zero_right]
  exact eq_neg_of_add_eq_zero_left h

private lemma pathMul_single_single {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (p q : AnyPath Arrow) (a b : K) :
    pathMul (Finsupp.single p a) (Finsupp.single q b) =
      letI := Classical.decEq V
      if h : p.2.1 = q.1 then
        Finsupp.single ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ (a * b)
      else 0 := by
  unfold pathMul
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by split_ifs <;> simp)]

private lemma pathMul_assoc {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g h : PathAlg K Arrow) :
    pathMul (pathMul f g) h = pathMul f (pathMul g h) := by
  induction f using Finsupp.induction with
  | zero => simp [pathMul_zero_left]
  | single_add p a f' _ _ ihf =>
    rw [pathMul_add_left, pathMul_add_left, pathMul_add_left, ihf]
    congr 1
    clear ihf
    induction g using Finsupp.induction with
    | zero => simp [pathMul_zero_left, pathMul_zero_right]
    | single_add q b g' _ _ ihg =>
      rw [pathMul_add_right, pathMul_add_left, pathMul_add_left, pathMul_add_right, ihg]
      congr 1
      clear ihg
      induction h using Finsupp.induction with
      | zero => simp [pathMul_zero_right]
      | single_add r c h' _ _ ihh =>
        rw [pathMul_add_right, pathMul_add_right, pathMul_add_right, ihh]
        congr 1
        rw [pathMul_single_single, pathMul_single_single]
        by_cases hpq : p.2.1 = q.1 <;> by_cases hqr : q.2.1 = r.1
        · simp only [hpq, hqr, ↓reduceDIte]
          rw [pathMul_single_single, pathMul_single_single]
          simp only [hpq, hqr, ↓reduceDIte, mul_assoc]
          congr 2
          rcases p with ⟨p1, p2, ppath⟩
          rcases q with ⟨q1, q2, qpath⟩
          rcases r with ⟨r1, r2, rpath⟩
          dsimp at hpq hqr
          subst hpq; subst hqr
          simp [Path.castStart, path_comp_assoc]
        · simp only [hpq, hqr, ↓reduceDIte, pathMul_zero_right]
          rw [pathMul_single_single]
          simp only [hqr, ↓reduceDIte]
        · simp only [hpq, hqr, ↓reduceDIte, pathMul_zero_left]
          rw [pathMul_single_single]
          simp only [hpq, ↓reduceDIte]
        · simp only [hpq, hqr, ↓reduceDIte, pathMul_zero_left, pathMul_zero_right]

private lemma pathMul_sum_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    {ι : Type*} (s : Finset ι) (f : PathAlg K Arrow) (g : ι → PathAlg K Arrow) :
    pathMul f (∑ i ∈ s, g i) = ∑ i ∈ s, pathMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pathMul_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pathMul_add_right, ih, Finset.sum_insert ha]

private lemma pathMul_zsmul_right {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (n : ℤ) (f g : PathAlg K Arrow) : pathMul f (n • g) = n • pathMul f g := by
  induction n using Int.induction_on with
  | zero => simp [pathMul_zero_right]
  | succ k ih =>
    rw [add_zsmul, one_zsmul, pathMul_add_right, ih, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, pathMul_add_right, pathMul_neg_right, ih,
      add_zsmul, neg_one_zsmul]

private lemma support_pathMul_subset {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g : PathAlg K Arrow) (r : AnyPath Arrow) (hr : r ∈ (pathMul f g).support) :
    ∃ p ∈ f.support, ∃ q ∈ g.support, ∃ h : p.2.1 = q.1,
      r = ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ := by
  rw [Finsupp.mem_support_iff] at hr
  unfold pathMul at hr
  rw [Finsupp.sum_apply] at hr
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  dsimp only at hpne
  rw [Finsupp.sum_apply] at hpne
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  by_cases heq : p.2.1 = q.1
  · simp only [heq, ↓reduceDIte] at hqne
    have hreq : ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart heq)⟩ = r := by
      by_contra hne
      exact hqne (Finsupp.single_eq_of_ne (Ne.symm hne))
    exact ⟨p, hp, q, hq, heq, hreq.symm⟩
  · simp only [heq, ↓reduceDIte, Finsupp.coe_zero, Pi.zero_apply] at hqne
    exact absurd rfl hqne

private lemma inArrowIdeal_iff {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (x : PathAlg K Arrow) :
    InArrowIdeal x ↔ ∀ p ∈ x.support, 1 ≤ p.2.2.length := by
  classical
  constructor
  · intro hx
    induction hx with
    | of_arrow a =>
      intro p hp
      have h1 := Finsupp.support_single_subset hp
      rw [Finset.mem_singleton] at h1
      subst h1
      simp [Path.length]
    | zero => intro p hp; simp at hp
    | add _ _ ih1 ih2 =>
      intro p hp
      rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
      · exact ih1 p h
      · exact ih2 p h
    | neg _ ih =>
      intro p hp
      rw [Finsupp.support_neg] at hp
      exact ih p hp
    | mul_left r _ ih =>
      intro p hp
      obtain ⟨p₁, _, p₂, hp₂, h, rfl⟩ := support_pathMul_subset r _ p hp
      have h2 := ih p₂ hp₂
      simp only [path_length_comp, path_length_castStart]
      omega
    | mul_right r _ ih =>
      intro p hp
      obtain ⟨p₁, hp₁, p₂, _, h, rfl⟩ := support_pathMul_subset _ r p hp
      have h1 := ih p₁ hp₁
      simp only [path_length_comp, path_length_castStart]
      omega
  · intro hlen
    induction x using Finsupp.induction with
    | zero => exact InArrowIdeal.zero
    | single_add p a x' hp ha ih =>
      have hp_mem : p ∈ (Finsupp.single p a + x').support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.mp hp, add_zero]
        exact ha
      have hp_len : 1 ≤ p.2.2.length := hlen p hp_mem
      have hx'_len : ∀ q ∈ x'.support, 1 ≤ q.2.2.length := by
        intro q hq
        apply hlen q
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        have hqp : p ≠ q := fun h => hp (h ▸ hq)
        rw [Finsupp.single_eq_of_ne hqp.symm, zero_add]
        exact Finsupp.mem_support_iff.mp hq
      apply InArrowIdeal.add _ (ih hx'_len)
      rcases p with ⟨u, v, path⟩
      cases path with
      | nil _ => simp [Path.length] at hp_len
      | cons arr rest =>
        have hmul : pathMul (Finsupp.single ⟨u, _, Path.cons arr (Path.nil _)⟩ (1 : K))
            (Finsupp.single ⟨_, v, rest⟩ a) = Finsupp.single ⟨u, v, Path.cons arr rest⟩ a := by
          rw [pathMul_single_single]
          simp [Path.castStart, Path.comp, one_mul]
        rw [← hmul]
        exact InArrowIdeal.mul_right _ (InArrowIdeal.of_arrow arr)

private noncomputable def pathPow {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (z : PathAlg K Arrow) : ℕ → PathAlg K Arrow
  | 0 => z
  | k + 1 => pathMul (pathPow z k) z

private lemma pathMul_pathPow_comm {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (z : PathAlg K Arrow) (k : ℕ) :
    pathMul z (pathPow z k) = pathPow z (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change pathMul z (pathMul (pathPow z m) z) = pathMul (pathPow z (m + 1)) z
    rw [← pathMul_assoc, ih]

private def HasChain {V : Type} (Arrow : V → V → Type) (S : Finset V) (k : ℕ) (u w : V) : Prop :=
  ∃ v : Fin (k + 2) → V,
    v 0 = u ∧
    v (Fin.last (k + 1)) = w ∧
    (∀ i : Fin (k + 1), v i.castSucc ∈ S) ∧
    (∀ i j : Fin (k + 2), i < j → ∃ p : Path Arrow (v i) (v j), 1 ≤ p.length)

private lemma support_pathPow_hasChain {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (z : PathAlg K Arrow) (hz : ∀ p ∈ z.support, 1 ≤ p.2.2.length) :
    letI := Classical.decEq V
    let S : Finset V := z.support.image (fun p => p.1)
    ∀ (k : ℕ) (q : AnyPath Arrow), q ∈ (pathPow z k).support → HasChain Arrow S k q.1 q.2.1 := by
  classical
  intro S k
  induction k with
  | zero =>
    intro q hq
    refine ⟨![q.1, q.2.1], rfl, rfl, ?_, ?_⟩
    · intro i
      fin_cases i
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact ⟨q.2.2, hz q hq⟩
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  | succ m ih =>
    intro q hq
    obtain ⟨q₁, hq₁, q₂, hq₂, heq, rfl⟩ := support_pathMul_subset (pathPow z m) z q hq
    obtain ⟨v₁, hv0, hvlast, hvS, hvpath⟩ := ih q₁ hq₁
    let v : Fin (m + 3) → V := Fin.snoc v₁ q₂.2.1
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · simp [v, hv0]
    · simp [v]
    · intro i
      by_cases hi : i.val < m + 1
      · have hcast : i.castSucc = (⟨i.val, hi⟩ : Fin (m + 1)).castSucc.castSucc := by ext; rfl
        rw [hcast]
        simpa [v] using hvS ⟨i.val, hi⟩
      · have hlast : i = Fin.last (m + 1) := by ext; simp; omega
        rw [hlast]
        have hval : v (Fin.last (m + 1)).castSucc = q₂.1 := by
          simp [v, hvlast, heq]
        rw [hval]
        exact Finset.mem_image.mpr ⟨q₂, hq₂, rfl⟩
    · intro i j hij
      by_cases hj : j.val < m + 2
      · let i' : Fin (m + 2) := ⟨i.val, by omega⟩
        let j' : Fin (m + 2) := ⟨j.val, hj⟩
        have hi_eq : i = i'.castSucc := by ext; rfl
        have hj_eq : j = j'.castSucc := by ext; rfl
        rw [hi_eq, hj_eq]
        dsimp [v]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hvpath i' j' (show i'.val < j'.val from hij)
      · have hj_last : j = Fin.last (m + 2) := by ext; simp; omega
        rw [hj_last]
        have hvj : v (Fin.last (m + 2)) = q₂.2.1 := by simp [v]
        by_cases hi : i.val < m + 1
        · let i' : Fin (m + 2) := ⟨i.val, by omega⟩
          have hi_eq : i = i'.castSucc := by ext; rfl
          rw [hi_eq, hvj]
          obtain ⟨p₁, hp₁⟩ := hvpath i' (Fin.last (m + 1)) (show i'.val < (Fin.last (m + 1)).val by simp [i']; omega)
          have hvi : v i'.castSucc = v₁ i' := by simp [v]
          rw [hvi]
          have hmid : v₁ (Fin.last (m + 1)) = q₂.1 := hvlast.trans heq
          refine ⟨p₁.comp (q₂.2.2.castStart hmid), ?_⟩
          rw [path_length_comp, path_length_castStart]
          omega
        · have hi_last : i = (Fin.last (m + 1)).castSucc := by ext; simp; omega
          rw [hi_last, hvj]
          have hvi : v (Fin.last (m + 1)).castSucc = q₂.1 := by simp [v, hvlast, heq]
          rw [hvi]
          exact ⟨q₂.2.2, hz q₂ hq₂⟩

private lemma pathPow_eq_zero {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (hacyc : Acyclic Arrow) (z : PathAlg K Arrow)
    (hz : ∀ p ∈ z.support, 1 ≤ p.2.2.length) :
    ∃ N : ℕ, pathPow z N = 0 := by
  classical
  let S : Finset V := z.support.image (fun p => p.1)
  refine ⟨S.card, ?_⟩
  by_contra hne
  have hsupp : (pathPow z S.card).support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨q, hq⟩ := hsupp
  obtain ⟨v, _, _, hvS, hvpath⟩ := support_pathPow_hasChain z hz S.card q hq
  have hcard : S.card < (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
  obtain ⟨i₁, _, i₂, _, hine, heqv⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun i _ => hvS i)
  have hlt_or : i₁ < i₂ ∨ i₂ < i₁ := lt_or_gt_of_ne hine
  rcases hlt_or with hlt | hlt
  · obtain ⟨p, hp⟩ := hvpath i₁.castSucc i₂.castSucc (show i₁.castSucc.val < i₂.castSucc.val from hlt)
    have h0 := hacyc (v i₂.castSucc) (p.castStart heqv.symm)
    rw [path_length_castStart] at h0
    omega
  · obtain ⟨p, hp⟩ := hvpath i₂.castSucc i₁.castSucc (show i₂.castSucc.val < i₁.castSucc.val from hlt)
    have h0 := hacyc (v i₁.castSucc) (p.castStart heqv)
    rw [path_length_castStart] at h0
    omega

private lemma quasiRegular_of_inArrowIdeal {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (hacyc : Acyclic Arrow) (z : PathAlg K Arrow) (hz : InArrowIdeal z) :
    ∃ y : PathAlg K Arrow, z + y + pathMul z y = 0 := by
  obtain ⟨N, hN⟩ := pathPow_eq_zero hacyc z ((inArrowIdeal_iff z).mp hz)
  let y : PathAlg K Arrow := ∑ j ∈ Finset.range N, ((-1 : ℤ) ^ (j + 1)) • pathPow z j
  refine ⟨y, ?_⟩
  have hmul : pathMul z y = ∑ j ∈ Finset.range N, ((-1 : ℤ) ^ (j + 1)) • pathPow z (j + 1) := by
    dsimp [y]
    rw [pathMul_sum_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [pathMul_zsmul_right, pathMul_pathPow_comm]
  rw [hmul]
  have htel :
      (∑ j ∈ Finset.range N, ((-1 : ℤ) ^ (j + 1)) • pathPow z j) +
      (∑ j ∈ Finset.range N, ((-1 : ℤ) ^ (j + 1)) • pathPow z (j + 1)) +
      z = ((-1 : ℤ) ^ N) • pathPow z N := by
    clear hN hmul
    induction N with
    | zero => simp [pathPow]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hcancel : ((-1 : ℤ) ^ m) • pathPow z m + ((-1 : ℤ) ^ (m + 1)) • pathPow z m = 0 := by
        rw [← add_zsmul, pow_succ]
        have : (-1 : ℤ) ^ m + (-1 : ℤ) ^ m * (-1) = 0 := by ring
        rw [this, zero_zsmul]
      have hrearr :
          ((∑ j ∈ Finset.range m, ((-1 : ℤ) ^ (j + 1)) • pathPow z j) +
            ((-1 : ℤ) ^ (m + 1)) • pathPow z m) +
          ((∑ j ∈ Finset.range m, ((-1 : ℤ) ^ (j + 1)) • pathPow z (j + 1)) +
            ((-1 : ℤ) ^ (m + 1)) • pathPow z (m + 1)) + z =
          (((∑ j ∈ Finset.range m, ((-1 : ℤ) ^ (j + 1)) • pathPow z j) +
            (∑ j ∈ Finset.range m, ((-1 : ℤ) ^ (j + 1)) • pathPow z (j + 1)) + z) +
            ((-1 : ℤ) ^ (m + 1)) • pathPow z m) +
          ((-1 : ℤ) ^ (m + 1)) • pathPow z (m + 1) := by abel
      rw [hrearr, ih, hcancel, zero_add]
  rw [show z + y + ∑ j ∈ Finset.range N, ((-1 : ℤ) ^ (j + 1)) • pathPow z (j + 1) =
    (∑ j ∈ Finset.range N, ((-1 : ℤ) ^ (j + 1)) • pathPow z j) +
    (∑ j ∈ Finset.range N, ((-1 : ℤ) ^ (j + 1)) • pathPow z (j + 1)) + z by dsimp [y]; abel]
  rw [htel, hN, smul_zero]

private lemma pathMul_nil_eval {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}
    (f g : PathAlg K Arrow) (v : V) :
    pathMul f g ⟨v, v, Path.nil v⟩ = f ⟨v, v, Path.nil v⟩ * g ⟨v, v, Path.nil v⟩ := by
  classical
  unfold pathMul
  rw [Finsupp.sum_apply]
  have hinner : ∀ (p : AnyPath Arrow) (a : K),
      (g.sum fun q b => if h : p.2.1 = q.1 then
        Finsupp.single (⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ : AnyPath Arrow) (a * b) else 0)
        (⟨v, v, Path.nil v⟩ : AnyPath Arrow) =
      if p = ⟨v, v, Path.nil v⟩ then a * g ⟨v, v, Path.nil v⟩ else 0 := by
    intro p a
    rw [Finsupp.sum_apply]
    by_cases hp : p = ⟨v, v, Path.nil v⟩
    · subst hp
      rw [if_pos rfl]
      have hterm : ∀ q : AnyPath Arrow, ∀ b : K,
          (if h : v = q.1 then
            Finsupp.single (⟨v, q.2.1, (Path.nil v).comp (q.2.2.castStart h)⟩ : AnyPath Arrow) (a * b) else 0)
            (⟨v, v, Path.nil v⟩ : AnyPath Arrow) =
          if q = ⟨v, v, Path.nil v⟩ then a * b else 0 := by
        intro q b
        by_cases hq : q = ⟨v, v, Path.nil v⟩
        · subst hq; simp [Path.castStart, Path.comp]
        · rw [if_neg hq]
          split_ifs with h1
          · apply Finsupp.single_eq_of_ne
            intro heq
            rcases q with ⟨q1, q2, qpath⟩
            dsimp at h1
            subst h1
            have hq' : (⟨v, q2, qpath⟩ : AnyPath Arrow) = ⟨v, v, Path.nil v⟩ := by
              simpa [Path.castStart, Path.comp] using heq.symm
            exact hq hq'
          · rfl
      rw [Finsupp.sum]
      calc ∑ q ∈ g.support, (if h : v = q.1 then
              Finsupp.single (⟨v, q.2.1, (Path.nil v).comp (q.2.2.castStart h)⟩ : AnyPath Arrow) (a * g q) else 0)
              (⟨v, v, Path.nil v⟩ : AnyPath Arrow)
          = ∑ q ∈ g.support, (if q = ⟨v, v, Path.nil v⟩ then a * g q else 0) :=
              Finset.sum_congr rfl (fun q _ => hterm q (g q))
        _ = a * g ⟨v, v, Path.nil v⟩ := by
              rw [Finset.sum_ite_eq']
              split_ifs with hmem
              · rfl
              · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    · rw [if_neg hp]
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro q _
      split_ifs with h1
      · apply Finsupp.single_eq_of_ne
        intro heq
        have hlen := congrArg (fun r : AnyPath Arrow => r.2.2.length) heq
        simp only [path_length_comp, path_length_castStart, Path.length] at hlen
        have hp0 : p.2.2.length = 0 := by omega
        rcases p with ⟨p1, p2, ppath⟩
        cases ppath with
        | nil _ =>
          have h1v : p1 = v := (congrArg Sigma.fst heq).symm
          subst h1v
          exact hp rfl
        | cons _ _ => simp [Path.length] at hp0
      · rfl
  rw [Finsupp.sum]
  calc ∑ p ∈ f.support, (g.sum fun q b => if h : p.2.1 = q.1 then
          Finsupp.single (⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ : AnyPath Arrow) (f p * b) else 0)
          (⟨v, v, Path.nil v⟩ : AnyPath Arrow)
      = ∑ p ∈ f.support, (if p = ⟨v, v, Path.nil v⟩ then f p * g ⟨v, v, Path.nil v⟩ else 0) :=
          Finset.sum_congr rfl (fun p _ => hinner p (f p))
    _ = f ⟨v, v, Path.nil v⟩ * g ⟨v, v, Path.nil v⟩ := by
          rw [Finset.sum_ite_eq']
          split_ifs with hmem
          · rfl
          · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]

end OMA.P_mo_283649

theorem OMA.solution : type_of% @OMA.S_mo_283649.main := by
  intro K _ V Arrow hacyc x
  constructor
  · intro hjac
    rw [OMA.P_mo_283649.inArrowIdeal_iff]
    intro p hp
    by_contra hlt
    have h0 : p.2.2.length = 0 := by omega
    rcases p with ⟨u, v, ppath⟩
    cases ppath with
    | cons _ _ => simp [OMA.S_mo_283649.Path.length] at h0
    | nil _ =>
      have hx_ne : x ⟨u, u, OMA.S_mo_283649.Path.nil u⟩ ≠ 0 := Finsupp.mem_support_iff.mp hp
      let r : OMA.S_mo_283649.PathAlg K Arrow :=
        Finsupp.single ⟨u, u, OMA.S_mo_283649.Path.nil u⟩ (-(x ⟨u, u, OMA.S_mo_283649.Path.nil u⟩)⁻¹)
      obtain ⟨y, hy⟩ := hjac 0 r
      simp only [zero_zsmul, zero_add] at hy
      have hev := congrArg (fun f : OMA.S_mo_283649.PathAlg K Arrow =>
        f ⟨u, u, OMA.S_mo_283649.Path.nil u⟩) hy
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply,
        OMA.P_mo_283649.pathMul_nil_eval] at hev
      have hru : r ⟨u, u, OMA.S_mo_283649.Path.nil u⟩ = -(x ⟨u, u, OMA.S_mo_283649.Path.nil u⟩)⁻¹ :=
        Finsupp.single_eq_same
      rw [hru, neg_mul, inv_mul_cancel₀ hx_ne] at hev
      have h1 : (-1 : K) = 0 := by linear_combination hev
      exact neg_ne_zero.mpr one_ne_zero h1
  · intro harrow n r
    have hnx : OMA.S_mo_283649.InArrowIdeal (n • x) := by
      induction n using Int.induction_on with
      | zero => simpa using OMA.S_mo_283649.InArrowIdeal.zero
      | succ k ih =>
        rw [add_zsmul, one_zsmul]
        exact OMA.S_mo_283649.InArrowIdeal.add ih harrow
      | pred k ih =>
        rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul]
        exact OMA.S_mo_283649.InArrowIdeal.add ih (OMA.S_mo_283649.InArrowIdeal.neg harrow)
    have hz : OMA.S_mo_283649.InArrowIdeal (n • x + OMA.S_mo_283649.pathMul r x) :=
      OMA.S_mo_283649.InArrowIdeal.add hnx (OMA.S_mo_283649.InArrowIdeal.mul_left r harrow)
    exact OMA.P_mo_283649.quasiRegular_of_inArrowIdeal hacyc _ hz
