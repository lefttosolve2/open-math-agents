import OMAStatements.S_mo_191347

-- Crux: For every finite type α, permutation x of α, and points a b moved by x
-- lying on distinct cycles of the same length d, there exists a permutation s
-- commuting with x, exchanging the two cycles, fixing every other point,
-- with s * s = 1 and sign s = (-1) ^ d.

open Equiv Equiv.Perm OMA.S_mo_191347

namespace OMA.Mo191347

variable {G : Type} [Group G]

private theorem center_iff {x y : G} :
    y ∈ centralizerCenter x ↔ Commute y x ∧
      ∀ z : G, Commute z x → Commute y z := by
  classical
  let C := Subgroup.centralizer ({x} : Set G)
  have hc (z : G) : z ∈ C ↔ Commute z x := by
    change z ∈ Subgroup.centralizer ({x} : Set G) ↔ _
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h
      first | exact h x (by simp) | exact (h x (by simp)).symm
    · intro h b hb
      obtain rfl : b = x := by simpa using hb
      first | exact h | exact h.symm
  change y ∈ (Subgroup.center C).map C.subtype ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(hc _).1 a.property, fun z hz => ?_⟩
    have h := (Subgroup.mem_center_iff.mp ha) (⟨z, (hc _).2 hz⟩ : C)
    first | exact congrArg Subtype.val h | exact (congrArg Subtype.val h).symm
  · rintro ⟨hy, h⟩
    refine ⟨⟨y, (hc _).2 hy⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro z
    apply Subtype.ext
    first | exact h z ((hc _).1 z.property) | exact (h z ((hc _).1 z.property)).symm

private theorem powers_le (x : G) : Subgroup.zpowers x ≤ centralizerCenter x := by
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact center_iff.mpr ⟨(Commute.refl x).zpow_left k,
    fun z hz => hz.symm.zpow_left k⟩

section Perm

variable {α : Type} [Fintype α] [DecidableEq α]
variable {x y : Perm α} {a b : α}

private theorem comm_apply (h : Commute y x) (i : α) : y (x i) = x (y i) :=
  DFunLike.congr_fun h.eq i

private theorem comm_pow_apply (h : Commute y x) (i : α) (k : ℕ) :
    y ((x ^ k) i) = (x ^ k) (y i) := comm_apply (h.pow_right k) i

private theorem sameCycle_map (h : Commute y x) (h' : x.SameCycle a b) :
    x.SameCycle (y a) (y b) := by
  obtain ⟨k, hk⟩ := h'
  exact ⟨k, (comm_apply (h.zpow_right k) a).symm.trans (congrArg y hk)⟩

private theorem sameCycle_map_iff (h : Commute y x) :
    x.SameCycle (y a) (y b) ↔ x.SameCycle a b := by
  constructor
  · intro hab
    simpa using sameCycle_map h.inv_left hab
  · exact sameCycle_map h

private theorem comm_fixed (h : Commute y x) (i : α) :
    x (y i) = y i ↔ x i = i := by
  rw [← comm_apply h i, y.injective.eq_iff]

private theorem comm_support (h : Commute y x) (i : α) :
    y i ∈ x.support ↔ i ∈ x.support := by
  simp only [mem_support, ne_eq, comm_fixed h i]

private theorem cycle_comm (x : Perm α) (a : α) : Commute (x.cycleOf a) x := by
  ext i
  simp only [mul_apply, cycleOf_apply, sameCycle_apply_right]
  split <;> simp_all

private theorem cycle_map (h : Commute y x) (a : α) :
    y * x.cycleOf a = x.cycleOf (y a) * y := by
  ext i
  simp only [mul_apply, cycleOf_apply, sameCycle_map_iff h]
  split
  · exact comm_apply h i
  · rfl

private theorem sameCycle_power (h : x.SameCycle a b) : ∃ k : ℕ, (x ^ k) a = b := by
  obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq x
  exact ⟨k, hk⟩

private theorem pow_fixed (h : x a = a) (k : ℕ) : (x ^ k) a = a := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ', mul_apply, ih, h]

private theorem length_map (h : Commute y x) (a : α) :
    orderOf (x.cycleOf (y a)) = orderOf (x.cycleOf a) := by
  by_cases ha : x a = a
  · rw [(cycleOf_eq_one_iff x (x := a)).mpr ha, (cycleOf_eq_one_iff x (x := y a)).mpr ((comm_fixed h a).2 ha)]
  · have hb : x (y a) ≠ y a := fun hh => ha ((comm_fixed h a).1 hh)
    rw [(isCycle_cycleOf _ ha).orderOf, (isCycle_cycleOf _ hb).orderOf]
    have he : y * x.cycleOf a * y⁻¹ = x.cycleOf (y a) := by
      rw [cycle_map h a, mul_assoc, mul_inv_cancel, mul_one]
    rw [← he, card_support_conj]

private theorem power_eq_on_cycle {k l : ℕ} (h : (x ^ k) a = (x ^ l) a)
    (hab : x.SameCycle a b) : (x ^ k) b = (x ^ l) b := by
  obtain ⟨j, rfl⟩ := sameCycle_power hab
  rw [comm_pow_apply ((Commute.refl x).pow_left k),
      comm_pow_apply ((Commute.refl x).pow_left l), h]

private theorem point_modEq {k l : ℕ} (h : (x ^ k) a = (x ^ l) a) :
    k ≡ l [MOD orderOf (x.cycleOf a)] := by
  apply pow_eq_pow_iff_modEq.mp
  ext i
  by_cases hi : x.SameCycle a i
  · rw [hi.cycleOf_eq, cycleOf_pow_apply_self, cycleOf_pow_apply_self]
    exact power_eq_on_cycle h hi
  · have hf := cycleOf_apply_of_not_sameCycle hi
    rw [pow_fixed hf, pow_fixed hf]

private theorem apply_of_modEq {k l : ℕ}
    (h : k ≡ l [MOD orderOf (x.cycleOf a)]) : (x ^ k) a = (x ^ l) a := by
  rw [← cycleOf_pow_apply_self x a k, ← cycleOf_pow_apply_self x a l,
    pow_eq_pow_iff_modEq.mpr h]

private theorem orbit_rotation (h : Commute y x) {k : ℕ}
    (ha : y a = (x ^ k) a) (hab : x.SameCycle a b) : y b = (x ^ k) b := by
  obtain ⟨j, rfl⟩ := sameCycle_power hab
  rw [comm_pow_apply h, comm_pow_apply ((Commute.refl x).pow_left k), ha]

private theorem support_subset (x : Perm α) (a : α) : (x.cycleOf a).support ⊆ x.support := by
  intro i hi
  apply mem_support.mpr
  intro hf
  apply mem_support.mp hi
  simp [cycleOf_apply, hf]

private theorem self_mem_cycle (ha : x a ≠ a) : a ∈ (x.cycleOf a).support := by
  simpa only [mem_support, cycleOf_apply_self] using ha

private theorem support_mem_cycle (h : Commute y x) (i : α) :
    y i ∈ (x.cycleOf (y a)).support ↔ i ∈ (x.cycleOf a).support := by
  simp only [mem_support_cycleOf_iff, sameCycle_map_iff h, comm_support h]

private theorem distinct_disjoint (h : x.cycleOf a ≠ x.cycleOf b) :
    _root_.Disjoint (x.cycleOf a).support (x.cycleOf b).support := by
  rw [Finset.disjoint_left]
  intro i ha hb
  rw [(mem_support_cycleOf_iff.mp ha).1.cycleOf_eq,
      (mem_support_cycleOf_iff.mp hb).1.cycleOf_eq] at h
  exact h rfl

private theorem block_mem_iff (x : Perm α) (a i : α) :
    x i ∈ (x.cycleOf a).support ↔ i ∈ (x.cycleOf a).support := by
  exact comm_support (cycle_comm x a).symm i

private def blockFun (A B : Finset α) (k : Perm α) (i : α) : α :=
  if i ∈ A then k i else if i ∈ B then k.symm i else i

private theorem blockInvol (A B : Finset α) (k : Perm α)
    (hd : _root_.Disjoint A B) (hk : ∀ i, k i ∈ B ↔ i ∈ A) :
    Function.Involutive (blockFun A B k) := by
  intro i
  by_cases ha : i ∈ A
  · have hb := (hk i).2 ha
    have hn : k i ∉ A := fun h => Finset.disjoint_left.mp hd h hb
    simp [blockFun, ha, hb, hn]
  · by_cases hb : i ∈ B
    · have ha' : k.symm i ∈ A := (hk (k.symm i)).mp (by simpa using hb)
      simp [blockFun, ha, hb, ha']
    · simp [blockFun, ha, hb]

private structure Exchange (x A B : Perm α) where
  perm : Perm α
  comm : Commute perm x
  invol : perm * perm = 1
  left : ∀ {i}, i ∈ A.support → perm i ∈ B.support
  right : ∀ {i}, i ∈ B.support → perm i ∈ A.support
  fixed : ∀ {i}, i ∉ A.support → i ∉ B.support → perm i = i
  sign_eq : sign perm = (-1) ^ orderOf A

private theorem exchange (ha : x a ≠ a) (hb : x b ≠ b)
    (hne : x.cycleOf a ≠ x.cycleOf b)
    (hlen : orderOf (x.cycleOf a) = orderOf (x.cycleOf b)) :
    Nonempty (Exchange x (x.cycleOf a) (x.cycleOf b)) := by
  let A := (x.cycleOf a).support
  let B := (x.cycleOf b).support
  have hcA := isCycle_cycleOf x ha
  have hcB := isCycle_cycleOf x hb
  have hcard : A.card = B.card := hcA.orderOf.symm.trans (hlen.trans hcB.orderOf)
  obtain ⟨k, hk⟩ := isConj_iff.mp (hcA.isConj hcB hcard)
  have he : k * x.cycleOf a = x.cycleOf b * k := by
    rw [← hk, mul_assoc, inv_mul_cancel, mul_one]
  have he' (i : α) : k ((x.cycleOf a) i) = (x.cycleOf b) (k i) :=
    DFunLike.congr_fun he i
  have hmap (i : α) : k i ∈ B ↔ i ∈ A := by
    change _ ∈ (x.cycleOf b).support ↔ _ ∈ (x.cycleOf a).support
    rw [mem_support, mem_support, ← he', k.injective.ne_iff]
  have hd : _root_.Disjoint A B := distinct_disjoint hne
  let F := blockFun A B k
  have hF := blockInvol A B k hd hmap
  let s : Perm α := ⟨F, F, hF.leftInverse, hF.rightInverse⟩
  have happ (i : α) : s i = if i ∈ A then k i else if i ∈ B then k.symm i else i := rfl
  have hl {i : α} (hi : i ∈ A) : s i ∈ B := by
    rw [happ, if_pos hi]
    exact (hmap i).2 hi
  have hr {i : α} (hi : i ∈ B) : s i ∈ A := by
    rw [happ, if_neg (fun h => Finset.disjoint_left.mp hd h hi), if_pos hi]
    exact (hmap _).1 (by simpa using hi)
  have hfix {i : α} (hi : i ∉ A) (hj : i ∉ B) : s i = i := by
    simp [happ, hi, hj]
  have hcomm : Commute s x := by
    show s * x = x * s
    ext i
    simp only [mul_apply]
    have hA : x i ∈ A ↔ i ∈ A := block_mem_iff x a i
    have hB : x i ∈ B ↔ i ∈ B := block_mem_iff x b i
    simp only [happ, hA, hB]
    split
    · rename_i hi
      have hj := (hmap i).2 hi
      have h := he' i
      rw [((mem_support_cycleOf_iff' ha).mp hi).cycleOf_apply,
        ((mem_support_cycleOf_iff' hb).mp hj).cycleOf_apply] at h
      exact h
    · split
      · rename_i hi
        have hj : k.symm i ∈ A := (hmap _).mp (by simpa using hi)
        apply k.injective
        have h := he' (k.symm i)
        rw [((mem_support_cycleOf_iff' ha).mp hj).cycleOf_apply] at h
        simp only [Equiv.apply_symm_apply] at h
        rw [((mem_support_cycleOf_iff' hb).mp hi).cycleOf_apply] at h
        simpa using h.symm
      · rfl
  have hinv : s * s = 1 := by
    ext i
    exact hF i
  have hsup : s.support = A ∪ B := by
    ext i
    simp only [Finset.mem_union, mem_support]
    constructor
    · intro h
      by_contra! hn
      exact h (hfix hn.1 hn.2)
    · rintro (hi | hi) heq
      · exact Finset.disjoint_left.mp hd hi (heq ▸ hl hi)
      · exact Finset.disjoint_left.mp hd (heq ▸ hr hi) hi
  have hsne : s ≠ 1 := by
    intro heq
    have hmem : a ∈ s.support := by rw [hsup]; exact Finset.mem_union_left _ (self_mem_cycle ha)
    simpa [heq] using hmem
  have ho : orderOf s = 2 := by
    have hdiv := orderOf_dvd_of_pow_eq_one (show s ^ 2 = 1 by simpa [pow_two] using hinv)
    exact (Nat.prime_two.eq_one_or_self_of_dvd _ hdiv).resolve_left
      (fun h => hsne (orderOf_eq_one_iff.mp h))
  obtain ⟨m, hm⟩ := cycleType_prime_order (ho ▸ Nat.prime_two)
  rw [ho] at hm
  have hmcard := sum_cycleType s
  rw [hm, Multiset.sum_replicate, hsup, Finset.card_union_of_disjoint hd, ← hcard] at hmcard
  simp only [nsmul_eq_mul] at hmcard
  norm_num at hmcard
  have hma : m + 1 = A.card := by omega
  have hsign : sign s = (-1) ^ orderOf (x.cycleOf a) := by
    rw [sign_of_cycleType', hm, Multiset.map_replicate, Multiset.prod_replicate,
      hcA.orderOf, ← hma]
    norm_num
  exact ⟨⟨s, hcomm, hinv, @hl, @hr, @hfix, hsign⟩⟩

private theorem cycle_repr {c : Perm α} (hc : c ∈ x.cycleFactorsFinset) :
    ∃ a, x a ≠ a ∧ c = x.cycleOf a := by
  obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  obtain rfl := cycle_is_cycleOf ha hc
  exact ⟨a, by simpa only [mem_support, cycleOf_apply_self] using ha, rfl⟩

private theorem card_cycles (x : Perm α) : x.cycleType.card = x.cycleFactorsFinset.card := by
  simp [cycleType_def]

private theorem length_iff {d : ℕ} :
    d ∈ x.cycleType ↔ ∃ a, x a ≠ a ∧ orderOf (x.cycleOf a) = d := by
  rw [cycleType_def, Multiset.mem_map]
  constructor
  · rintro ⟨c, hc, he⟩
    have hc' : c ∈ x.cycleFactorsFinset := hc
    obtain ⟨a, ha, rfl⟩ := cycle_repr hc'
    exact ⟨a, ha, (isCycle_cycleOf x ha).orderOf.trans he⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨x.cycleOf a, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr ha),
      (isCycle_cycleOf x ha).orderOf.symm⟩

private theorem same_of_cycle_eq (hb : x b ≠ b)
    (h : x.cycleOf a = x.cycleOf b) : x.SameCycle a b := by
  apply (mem_support_cycleOf_iff.mp ?_).1
  rw [h]
  exact self_mem_cycle hb

private theorem rotate_uniform (hy : Commute y x)
    (hpres : ∀ i, x i ≠ i → x.SameCycle i (y i))
    (hmove : ∀ i j, x i ≠ i → x j ≠ j →
      orderOf (x.cycleOf i) = orderOf (x.cycleOf j) → x.cycleOf i ≠ x.cycleOf j →
      ∃ z : Perm α, Commute z x ∧ Commute y z ∧ z i ∈ (x.cycleOf j).support)
    (d : ℕ) : ∃ k : ℕ, ∀ i, x i ≠ i → orderOf (x.cycleOf i) = d →
      y i = (x ^ k) i := by
  by_cases hd : d ∈ x.cycleType
  · obtain ⟨a, ha, hda⟩ := length_iff.mp hd
    obtain ⟨k, hk⟩ := sameCycle_power (hpres a ha)
    refine ⟨k, fun b hb hdb => ?_⟩
    by_cases hab : x.cycleOf a = x.cycleOf b
    · exact orbit_rotation hy hk.symm (same_of_cycle_eq hb hab)
    · obtain ⟨z, hz, hyz, hzb⟩ := hmove a b ha hb (hda.trans hdb.symm) hab
      have h : y (z a) = (x ^ k) (z a) := by
        rw [comm_apply hyz, ← comm_pow_apply hz, hk]
      exact orbit_rotation hy h ((mem_support_cycleOf_iff.mp hzb).1.symm)
  · exact ⟨0, fun a ha he => (hd (length_iff.mpr ⟨a, ha, he⟩)).elim⟩

private def fixed (x : Perm α) : Finset α := x.supportᶜ

private theorem mem_fixed (i : α) : i ∈ fixed x ↔ x i = i := by simp [fixed]

private theorem card_fixed {n : ℕ} (x : Perm (Fin n)) : (fixed x).card = fixedCount x := by
  simp [fixed, fixedCount, Finset.card_compl]

private theorem fixed_map (h : Commute y x) (i : α) :
    y i ∈ fixed x ↔ i ∈ fixed x := by simp only [mem_fixed, comm_fixed h]

private theorem swap_natural (z : Perm α) (a b i : α) :
    z (swap a b i) = swap (z a) (z b) (z i) := by
  simp only [Equiv.swap_apply_def, z.injective.eq_iff]
  split_ifs <;> rfl

private theorem fixed_swap (ha : x a = a) (hb : x b = b) : Commute (swap a b) x := by
  show swap a b * x = x * swap a b
  ext i
  simpa only [mul_apply, ha, hb] using (swap_natural x a b i).symm

private theorem fix_small (h : Commute y x) (hf : (fixed x).card ≤ 1)
    {i : α} (hi : x i = i) : y i = i :=
  Finset.card_le_one.mp hf _ ((fixed_map h _).2 (mem_fixed _ |>.2 hi)) _ (mem_fixed _ |>.2 hi)

private theorem fix_from_pairs (hy : Commute y x) (hf : (fixed x).card ≠ 2)
    (hp : ∀ i j, x i = i → x j = j → i ≠ j → y i ∈ ({i, j} : Finset α))
    {i : α} (hi : x i = i) : y i = i := by
  by_contra hn
  have hs : fixed x = {i, y i} := by
    ext j
    constructor
    · intro hj
      by_cases hji : j = i
      · simp [hji]
      · have h := hp i j hi ((mem_fixed _).mp hj) (Ne.symm hji)
        simp only [Finset.mem_insert, Finset.mem_singleton, hn, false_or] at h
        simp [h]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact (mem_fixed _).2 hi
      · exact (fixed_map hy _).2 ((mem_fixed _).2 hi)
  apply hf
  rw [hs]
  simp [Ne.symm hn]

private theorem fixed_pair_central (hf : fixed x = {a, b}) (hz : Commute y x) :
    Commute (swap a b) y := by
  have hza : y a = a ∨ y a = b := by
    simpa [hf] using (fixed_map hz a).mpr (by simp [hf])
  have hzb : y b = a ∨ y b = b := by
    simpa [hf] using (fixed_map hz b).mpr (by simp [hf])
  have hs : swap (y a) (y b) = swap a b := by
    rcases hza with ha | ha <;> rcases hzb with hb | hb
    · have := y.injective (ha.trans hb.symm)
      simp [ha, hb, this]
    · rw [ha, hb]
    · rw [ha, hb, Equiv.swap_comm]
    · have := y.injective (ha.trans hb.symm)
      simp [ha, hb, this]
  show swap a b * y = y * swap a b
  ext i
  simpa only [mul_apply, hs] using (swap_natural y a b i).symm

private def cut (x : Perm α) (P : α → Prop) [DecidablePred P]
    (h : ∀ i, P (x i) ↔ P i) : Perm α :=
  ofSubtype (x.subtypePerm h)

private theorem cut_apply (x : Perm α) (P : α → Prop) [DecidablePred P]
    (h : ∀ i, P (x i) ↔ P i) (i : α) :
    cut x P h i = if P i then x i else i := by
  by_cases hi : P i
  · simp [cut, ofSubtype_apply_of_mem, hi]
  · simp [cut, ofSubtype_apply_of_not_mem, hi]

private theorem symmetric_result (x : Perm α) :
    centralizerCenter x = Subgroup.zpowers x ↔
      (fixed x).card ≠ 2 ∧ (x.cycleType.toFinset : Set ℕ).Pairwise Nat.Coprime := by
  classical
  constructor
  · intro he
    constructor
    · intro hf
      obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hf
      have ha : x a = a := (mem_fixed _).mp (by simp [hs])
      have hb : x b = b := (mem_fixed _).mp (by simp [hs])
      have hc := center_iff.mpr ⟨fixed_swap ha hb, fun _ hz => fixed_pair_central hs hz⟩
      rw [he] at hc
      obtain ⟨k, hk⟩ : ∃ k : ℕ, x ^ k = swap a b := mem_powers_iff_mem_zpowers.mpr hc
      exact hab (by simpa [pow_fixed ha] using DFunLike.congr_fun hk a)
    · intro d hd e he' hde
      have hd' : d ∈ x.cycleType := by simpa using hd
      have he'' : e ∈ x.cycleType := by simpa using he'
      obtain ⟨a, ha, hda⟩ := length_iff.mp hd'
      obtain ⟨b, hb, hdb⟩ := length_iff.mp he''
      let P := fun i : α => orderOf (x.cycleOf i) = d
      have hP (z : Perm α) (hz : Commute z x) (i : α) : P (z i) ↔ P i := by
        simp only [P, length_map hz]
      let u := cut x P (hP x (Commute.refl x))
      have huu (i : α) : u i = if P i then x i else i := cut_apply _ _ _ _
      have hcomm (z : Perm α) (hz : Commute z x) : Commute u z := by
        show u * z = z * u
        ext i
        simp only [mul_apply, huu, hP z hz]
        split
        · exact (comm_apply hz i).symm
        · rfl
      have hc := center_iff.mpr ⟨hcomm x (Commute.refl x), hcomm⟩
      rw [he] at hc
      obtain ⟨k, hk⟩ : ∃ k : ℕ, x ^ k = u := mem_powers_iff_mem_zpowers.mpr hc
      have hka : k ≡ 1 [MOD d] := by
        rw [← hda]
        apply point_modEq
        simpa [huu, P, hda] using DFunLike.congr_fun hk a
      have hkb : k ≡ 0 [MOD e] := by
        rw [← hdb]
        apply point_modEq
        simpa [huu, P, hdb, Ne.symm hde] using DFunLike.congr_fun hk b
      exact Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp
        ((hka.of_dvd (Nat.gcd_dvd_left d e)).symm.trans
          (hkb.of_dvd (Nat.gcd_dvd_right d e))))
  · rintro ⟨hf, hcop⟩
    apply le_antisymm _ (powers_le x)
    intro y hc
    obtain ⟨hy, hcentral⟩ := center_iff.mp hc
    have hpres (i : α) (hi : x i ≠ i) : x.SameCycle i (y i) := by
      apply (mem_support_cycleOf_iff' hi).mp
      exact (comm_support (hcentral _ (cycle_comm x i)) i).mpr (self_mem_cycle hi)
    have hrot := rotate_uniform hy hpres (fun a b ha hb hl hne => by
      obtain ⟨s⟩ := exchange ha hb hne hl
      exact ⟨s.perm, s.comm, hcentral _ s.comm, s.left (self_mem_cycle ha)⟩)
    choose r hr using hrot
    obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset r id x.cycleType.toFinset
      (fun d hd => (zero_lt_one.trans (one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hd))).ne') hcop
    apply mem_powers_iff_mem_zpowers.mp
    refine ⟨k, ?_⟩
    ext i
    by_cases hi : x i = i
    · rw [pow_fixed hi]
      symm
      apply fix_from_pairs hy hf _ hi
      intro a b ha hb hab
      rw [← support_swap hab]
      exact (comm_support (hcentral _ (fixed_swap ha hb)) a).mpr (by simp [support_swap hab])
    · let d := orderOf (x.cycleOf i)
      have hd : d ∈ x.cycleType.toFinset := Multiset.mem_toFinset.mpr
        (length_iff.mpr ⟨i, hi, rfl⟩)
      exact (apply_of_modEq (hk d hd)).trans (hr d i hi rfl).symm

private theorem center_alt {x y : alternatingGroup α} :
    y ∈ centralizerCenter x ↔ Commute y.val x.val ∧
      ∀ z : Perm α, Commute z x.val → sign z = 1 → Commute y.val z := by
  rw [center_iff]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨congrArg Subtype.val h.eq, fun z hz hs => ?_⟩
    have h' := hh (⟨z, mem_alternatingGroup.mpr hs⟩ : alternatingGroup α)
      (show Commute (⟨z, mem_alternatingGroup.mpr hs⟩ : alternatingGroup α) x from Subtype.ext hz.eq)
    exact congrArg Subtype.val h'.eq
  · rintro ⟨h, hh⟩
    exact ⟨Subtype.ext h.eq, fun z hz =>
      Subtype.ext (hh z.val (congrArg Subtype.val hz.eq) (mem_alternatingGroup.mp z.prop)).eq⟩

private theorem prime_length {p : ℕ} (hp : p.Prime) (ho : orderOf x = p)
    {i : α} (hi : x i ≠ i) : orderOf (x.cycleOf i) = p := by
  have h : orderOf (x.cycleOf i) ∈ x.cycleType := length_iff.mpr ⟨i, hi, rfl⟩
  exact (hp.eq_one_or_self_of_dvd _ (ho ▸ dvd_of_mem_cycleType h)).resolve_left
    (one_lt_of_mem_cycleType h).ne'

private theorem prime_cycle_sign {p : ℕ} (hp : p.Prime) (ho : orderOf x = p)
    {i : α} (hi : x i ≠ i) : sign (x.cycleOf i) = -((-1 : ℤˣ) ^ p) := by
  have h := isCycle_cycleOf x hi
  rw [h.sign, ← h.orderOf, prime_length hp ho hi]

private theorem prime_type {p : ℕ} (hp : p.Prime) (ho : orderOf x = p) :
    x.cycleType = Multiset.replicate x.cycleFactorsFinset.card p := by
  obtain ⟨k, hk⟩ := cycleType_prime_order (ho ▸ hp)
  rw [ho] at hk
  have hc := congrArg Multiset.card hk
  simp only [card_cycles, Multiset.card_replicate] at hc
  rw [hc]
  exact hk

private theorem prime_moved {p : ℕ} (hp : p.Prime) (ho : orderOf x = p) :
    ∃ i, x i ≠ i := by
  by_contra! h
  have he : x = 1 := Equiv.ext h
  exact hp.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr he))

private theorem at_least_two_of_order_two (ho : orderOf x = 2) (hx : sign x = 1) :
    2 ≤ x.cycleFactorsFinset.card := by
  have ht := prime_type Nat.prime_two ho
  obtain ⟨i, hi⟩ := prime_moved Nat.prime_two ho
  have hpos := Finset.card_pos.mpr
    ⟨_, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hi)⟩
  by_contra! hn
  have hm : x.cycleFactorsFinset.card = 1 := by omega
  rw [sign_of_cycleType', ht, hm] at hx
  norm_num at hx

private theorem cycle_mem_map (h : Commute y x) (i : α) (hi : x i ≠ i) :
    x.cycleOf (y i) ∈ x.cycleFactorsFinset :=
  cycleOf_mem_cycleFactorsFinset_iff.mpr ((comm_support h i).mpr (mem_support.mpr hi))

private theorem third_cycle (hm : 2 < x.cycleFactorsFinset.card)
    (h : x.cycleOf a ≠ x.cycleOf b) :
    ∃ c, x c ≠ c ∧ x.cycleOf c ≠ x.cycleOf a ∧ x.cycleOf c ≠ x.cycleOf b := by
  have hcard : ({x.cycleOf a, x.cycleOf b} : Finset (Perm α)).card = 2 := by simp [h]
  obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard ▸ hm)
  obtain ⟨c, hc, rfl⟩ := cycle_repr hd
  exact ⟨c, hc, fun he => hd' (by simp [he]), fun he => hd' (by simp [he])⟩

private theorem two_fixed (hf : 1 < (fixed x).card) :
    ∃ u v, x u = u ∧ x v = v ∧ u ≠ v := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (fixed x).card)
  obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne hf u
  exact ⟨u, v, (mem_fixed _).mp hu, (mem_fixed _).mp hv, Ne.symm hvu⟩

private theorem odd_fixed_adjustment {p : ℕ} (hp : p.Prime) (ho : orderOf x = p)
    (hm : p = 2 ∨ 2 ≤ x.cycleFactorsFinset.card) :
    ∃ t : Perm α, Commute t x ∧ sign t = -1 ∧ ∀ i, x i = i → t i = i := by
  obtain ⟨a, ha⟩ := prime_moved hp ho
  by_cases h2 : p = 2
  · refine ⟨x.cycleOf a, cycle_comm x a, ?_, fun i hi => ?_⟩
    · rw [prime_cycle_sign hp ho ha, h2]
      norm_num
    · simp [cycleOf_apply, hi]
  · have hm' := hm.resolve_left h2
    obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne (by omega : 1 < x.cycleFactorsFinset.card)
      (x.cycleOf a)
    obtain ⟨b, hb, rfl⟩ := cycle_repr hB
    obtain ⟨s⟩ := exchange ha hb (Ne.symm hBA) ((prime_length hp ho ha).trans (prime_length hp ho hb).symm)
    refine ⟨s.perm, s.comm, ?_, fun i hi => s.fixed ?_ ?_⟩
    · rw [s.sign_eq, prime_length hp ho ha, (hp.odd_of_ne_two h2).neg_one_pow]
    · exact fun hh => mem_support.mp (support_subset x a hh) hi
    · exact fun hh => mem_support.mp (support_subset x b hh) hi

private theorem preserves_alt_cycles {p : ℕ} (hp : p.Prime) (ho : orderOf x = p)
    (hy : Commute y x) (hc : ∀ z : Perm α, Commute z x → sign z = 1 → Commute y z)
    (hm : p = 2 → 2 ≤ x.cycleFactorsFinset.card)
    (hex : ¬ (x.cycleFactorsFinset.card = 2 ∧ (fixed x).card ≤ 1))
    (i : α) (hi : x i ≠ i) : x.SameCycle i (y i) := by
  by_cases h2 : p = 2
  · by_contra hn
    have hj : x (y i) ≠ y i := fun h => hi ((comm_fixed hy i).mp h)
    have hne : x.cycleOf i ≠ x.cycleOf (y i) := fun h => hn (same_of_cycle_eq hj h)
    have hwrong : y i ∉ (x.cycleOf i).support := fun h => hn ((mem_support_cycleOf_iff.mp h).1)
    have ⟨t, hx, hs, ht, ht'⟩ : ∃ t : Perm α, Commute t x ∧ sign t = -1 ∧
        t i = i ∧ t (y i) = y i := by
      by_cases hf : 1 < (fixed x).card
      · obtain ⟨u, v, hu, hv, huv⟩ := two_fixed hf
        refine ⟨swap u v, fixed_swap hu hv, sign_swap huv, ?_, ?_⟩
        · exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hu)) (fun h => hi (h ▸ hv))
        · exact Equiv.swap_apply_of_ne_of_ne (fun h => hj (h ▸ hu)) (fun h => hj (h ▸ hv))
      · have hgt : 2 < x.cycleFactorsFinset.card := by
          have := hm h2
          by_contra! hle
          exact hex ⟨by omega, by omega⟩
        obtain ⟨c, hcm, hci, hcj⟩ := third_cycle hgt hne
        refine ⟨x.cycleOf c, cycle_comm x c, ?_, ?_, ?_⟩
        · rw [prime_cycle_sign hp ho hcm, h2]
          norm_num
        · exact notMem_support.mp (fun hmem => hci ((mem_support_cycleOf_iff.mp hmem).1.cycleOf_eq))
        · exact notMem_support.mp (fun hmem => hcj ((mem_support_cycleOf_iff.mp hmem).1.cycleOf_eq))
    have heven : sign (x.cycleOf i * t) = 1 := by
      rw [Equiv.Perm.sign_mul, prime_cycle_sign hp ho hi, h2, hs]
      norm_num
    have hcc := hc _ ((cycle_comm x i).mul_left hx) heven
    have hmem : i ∈ (x.cycleOf i * t).support := by
      simpa only [mem_support, mul_apply, ht, cycleOf_apply_self] using hi
    have hmem' := (comm_support hcc i).mpr hmem
    exact hwrong (by simpa only [mem_support, mul_apply, ht'] using hmem')
  · have heven : sign (x.cycleOf i) = 1 := by
      rw [prime_cycle_sign hp ho hi, (hp.odd_of_ne_two h2).neg_one_pow, neg_neg]
    exact (mem_support_cycleOf_iff' hi).mp
      ((comm_support (hc _ (cycle_comm x i) heven) _).mpr (self_mem_cycle hi))

private theorem moves_alt_cycles {p : ℕ} (hp : p.Prime) (ho : orderOf x = p)
    (hc : ∀ z : Perm α, Commute z x → sign z = 1 → Commute y z)
    (hex : ¬ (x.cycleFactorsFinset.card = 2 ∧ (fixed x).card ≤ 1))
    (ha : x a ≠ a) (hb : x b ≠ b) (hne : x.cycleOf a ≠ x.cycleOf b) :
    ∃ z : Perm α, Commute z x ∧ Commute y z ∧ z a ∈ (x.cycleOf b).support := by
  have hlen {i : α} (hi : x i ≠ i) := prime_length hp ho hi
  obtain ⟨s⟩ := exchange ha hb hne ((hlen ha).trans (hlen hb).symm)
  have hsa := s.left (self_mem_cycle ha)
  by_cases h2 : p = 2
  · have hs : sign s.perm = 1 := by rw [s.sign_eq, hlen ha, h2]; norm_num
    exact ⟨s.perm, s.comm, hc _ s.comm hs, hsa⟩
  · have hodd := (hp.odd_of_ne_two h2).neg_one_pow (α := ℤˣ)
    have hs : sign s.perm = -1 := by rw [s.sign_eq, hlen ha, hodd]
    by_cases hf : 1 < (fixed x).card
    · obtain ⟨u, v, hu, hv, huv⟩ := two_fixed hf
      have hcomm := s.comm.mul_left (fixed_swap hu hv)
      have hsign : sign (s.perm * swap u v) = 1 := by rw [Equiv.Perm.sign_mul, hs, sign_swap huv]; norm_num
      refine ⟨s.perm * swap u v, hcomm, hc _ hcomm hsign, ?_⟩
      have hau : a ≠ u := fun h => ha (h ▸ hu)
      have hav : a ≠ v := fun h => ha (h ▸ hv)
      rw [mul_apply, Equiv.swap_apply_of_ne_of_ne hau hav]
      exact hsa
    · have hsub : ({x.cycleOf a, x.cycleOf b} : Finset (Perm α)) ⊆ x.cycleFactorsFinset := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr ha)
        · exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hb)
      have hcard := Finset.card_le_card hsub
      have hgt : 2 < x.cycleFactorsFinset.card := by
        simp [hne] at hcard
        by_contra! hle
        exact hex ⟨by omega, by omega⟩
      obtain ⟨c, hcm, hca, hcb⟩ := third_cycle hgt hne
      obtain ⟨t⟩ := exchange ha hcm (Ne.symm hca) ((hlen ha).trans (hlen hcm).symm)
      have hcomm := t.comm.mul_left s.comm
      have hsign : sign (t.perm * s.perm) = 1 := by
        rw [Equiv.Perm.sign_mul, hs, t.sign_eq, hlen ha, hodd]
        norm_num
      refine ⟨t.perm * s.perm, hcomm, hc _ hcomm hsign, ?_⟩
      have hd₁ := Finset.disjoint_left.mp (distinct_disjoint hne)
      have hd₂ := Finset.disjoint_left.mp (distinct_disjoint hcb)
      rw [mul_apply, t.fixed (fun h => hd₁ h hsa) (fun h => hd₂ h hsa)]
      exact hsa

private def fixedPart (h : Commute y x) : Perm (Function.fixedPoints x) :=
  y.subtypePerm (comm_fixed h)

private theorem fixedPart_card (x : Perm α) :
    Nat.card (Function.fixedPoints x) = (fixed x).card := by
  rw [Nat.card_eq_fintype_card, card_fixedPoints, sum_cycleType]
  exact (Finset.card_compl x.support).symm

private theorem split_fixed (hy : Commute y x) (k : ℕ)
    (hk : ∀ i, x i ≠ i → y i = (x ^ k) i) :
    y = (x ^ k) * ofSubtype (fixedPart hy) := by
  ext i
  simp only [mul_apply]
  by_cases hi : x i = i
  · rw [ofSubtype_apply_of_mem _ (show i ∈ Function.fixedPoints x from hi)]
    change y i = (x ^ k) (y i)
    exact (pow_fixed ((comm_fixed hy _).mpr hi) k).symm
  · rw [ofSubtype_apply_of_not_mem _ (show i ∉ Function.fixedPoints x from hi)]
    exact hk i hi

private theorem fixedPart_sign (hy : Commute y x) (hx : sign x = 1) (hy' : sign y = 1) (k : ℕ)
    (hk : ∀ i, x i ≠ i → y i = (x ^ k) i) : sign (fixedPart hy) = 1 := by
  have h := congrArg sign (split_fixed hy k hk)
  simpa [Equiv.Perm.sign_mul, sign_ofSubtype, hx, hy'] using h.symm

private theorem fix_many (hy : Commute y x)
    (hc : ∀ z : Perm α, Commute z x → sign z = 1 → Commute y z)
    (hf : 3 < (fixed x).card) {i : α} (hi : x i = i) : y i = i := by
  by_contra hne
  have ht : ({i, y i} : Finset α).card < (fixed x).card := by simp [Ne.symm hne]; omega
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  have hai : a ≠ i := fun h => ha' (by simp [h])
  have hay : a ≠ y i := fun h => ha' (by simp [h])
  have ht' : ({i, y i, a} : Finset α).card < (fixed x).card := by
    have hh : ({i, y i, a} : Finset α).card ≤ 3 := by
      calc
        _ ≤ ({y i, a} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({a} : Finset α).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ = 3 := by simp
    omega
  obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card ht'
  have hbi : b ≠ i := fun h => hb' (by simp [h])
  have hby : b ≠ y i := fun h => hb' (by simp [h])
  have hba : b ≠ a := fun h => hb' (by simp [h])
  have hc' := hc (swap i a * swap i b)
    ((fixed_swap hi ((mem_fixed _).mp ha)).mul_left (fixed_swap hi ((mem_fixed _).mp hb)))
    (by rw [Equiv.Perm.sign_mul, sign_swap (Ne.symm hai), sign_swap (Ne.symm hbi)]; norm_num)
  have hs : i ∈ (swap i a * swap i b).support := by
    simpa [mem_support, mul_apply, Equiv.swap_apply_of_ne_of_ne hbi hba] using hbi
  have hs' := (comm_support hc' i).mpr hs
  exact mem_support.mp hs' (by
    simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hne (Ne.symm hby),
      Equiv.swap_apply_of_ne_of_ne hne (Ne.symm hay)])

private theorem alt_positive {p : ℕ} (X : alternatingGroup α) (hp : p.Prime)
    (ho : orderOf X.val = p)
    (h₂ : ¬ (X.val.cycleFactorsFinset.card = 2 ∧ (fixed X.val).card ≤ 1))
    (h₃ : ¬ (p ≠ 2 ∧ X.val.cycleFactorsFinset.card = 1 ∧ (fixed X.val).card = 3)) :
    centralizerCenter X = Subgroup.zpowers X := by
  classical
  apply le_antisymm _ (powers_le X)
  intro Y hY
  let x := X.val
  let y := Y.val
  change ¬ (p ≠ 2 ∧ x.cycleFactorsFinset.card = 1 ∧ (fixed x).card = 3) at h₃
  have hx : sign x = 1 := mem_alternatingGroup.mp X.prop
  have hy' : sign y = 1 := mem_alternatingGroup.mp Y.prop
  obtain ⟨hy, hc⟩ := center_alt.mp hY
  change Commute y x at hy
  change ∀ z : Perm α, Commute z x → sign z = 1 → Commute y z at hc
  have hm : p = 2 → 2 ≤ x.cycleFactorsFinset.card := fun h => at_least_two_of_order_two (ho.trans h) hx
  obtain ⟨k, hk⟩ := rotate_uniform hy (preserves_alt_cycles hp ho hy hc hm h₂)
    (fun a b ha hb _ hne => moves_alt_cycles hp ho hc h₂ ha hb hne) p
  have hrot (i : α) (hi : x i ≠ i) : y i = (x ^ k) i :=
    hk i hi (prime_length hp ho hi)
  apply mem_powers_iff_mem_zpowers.mp
  refine ⟨k, Subtype.ext ?_⟩
  change x ^ k = y
  by_cases hf : (fixed x).card ≤ 2
  · have hb := alternatingGroup.eq_bot_of_card_le_two ((fixedPart_card x).symm ▸ hf)
    have he : fixedPart hy = 1 := by
      have ht := mem_alternatingGroup.mpr (fixedPart_sign hy hx hy' k hrot)
      rwa [hb, Subgroup.mem_bot] at ht
    rw [split_fixed hy k hrot, he, map_one, mul_one]
  · ext i
    by_cases hi : x i = i
    · rw [pow_fixed hi]
      symm
      by_cases hf' : 3 < (fixed x).card
      · exact fix_many hy hc hf' hi
      · have hf3 : (fixed x).card = 3 := by omega
        have hz : p = 2 ∨ 2 ≤ x.cycleFactorsFinset.card := by
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · right
            obtain ⟨a, ha⟩ := prime_moved hp ho
            have hpos : 0 < x.cycleFactorsFinset.card := Finset.card_pos.mpr
              ⟨_, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr ha)⟩
            by_contra! hn
            exact h₃ ⟨hp2, by omega, hf3⟩
        obtain ⟨t, ht, ht', hfix⟩ := odd_fixed_adjustment hp ho hz
        apply fix_from_pairs hy (by omega) _ hi
        intro a b ha hb hab
        have hs : sign (t * swap a b) = 1 := by
          rw [Equiv.Perm.sign_mul, ht', sign_swap hab]
          norm_num
        have hc' := hc _ (ht.mul_left (fixed_swap ha hb)) hs
        have heq (j : α) (hj : x j = j) : (t * swap a b) j = swap a b j :=
          hfix _ ((comm_fixed (fixed_swap ha hb) _).mpr hj)
        have hmem : a ∈ (t * swap a b).support := by
          simpa [mem_support, heq _ ha, Ne.symm hab]
        have hma := (comm_support hc' _).mpr hmem
        rw [← support_swap hab, mem_support]
        simpa only [mem_support, heq _ ((comm_fixed hy a).mpr ha)] using hma
    · exact (hrot i hi).symm

private theorem covers_two (hAB : x.cycleFactorsFinset = {x.cycleOf a, x.cycleOf b})
    {i : α} (hi : x i ≠ i) :
    i ∈ (x.cycleOf a).support ∨ i ∈ (x.cycleOf b).support := by
  have hm := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hi)
  rw [hAB, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact Or.inl (h ▸ self_mem_cycle hi)
  · exact Or.inr (h ▸ self_mem_cycle hi)

private theorem glue_two (hAB : x.cycleFactorsFinset = {x.cycleOf a, x.cycleOf b})
    (hne : x.cycleOf a ≠ x.cycleOf b) {k l : ℕ}
    (hf : ∀ i, x i = i → y i = i)
    (hA : ∀ i ∈ (x.cycleOf a).support, y i = (x ^ k) i)
    (hB : ∀ i ∈ (x.cycleOf b).support, y i = (x ^ l) i) :
    y = x.cycleOf a ^ k * x.cycleOf b ^ l := by
  have hd := Finset.disjoint_left.mp (distinct_disjoint hne)
  ext i
  simp only [mul_apply]
  by_cases hi : x i = i
  · rw [hf i hi, pow_fixed (show (x.cycleOf b) i = i by simp [cycleOf_apply, hi]),
      pow_fixed (show (x.cycleOf a) i = i by simp [cycleOf_apply, hi])]
  · rcases covers_two hAB hi with ha | hb
    · rw [pow_fixed (notMem_support.mp (fun hj => hd ha hj)),
        (mem_support_cycleOf_iff.mp ha).1.cycleOf_eq, cycleOf_pow_apply_self]
      exact hA i ha
    · have hb' : (x.cycleOf b ^ l) i ∈ (x.cycleOf b).support := pow_apply_mem_support.mpr hb
      rw [pow_fixed (notMem_support.mp (fun hj => hd hj hb')),
        (mem_support_cycleOf_iff.mp hb).1.cycleOf_eq, cycleOf_pow_apply_self]
      exact hB i hb

private theorem two_cycle_decomp
    (hAB : x.cycleFactorsFinset = {x.cycleOf a, x.cycleOf b})
    (hne : x.cycleOf a ≠ x.cycleOf b) (ha : x a ≠ a) (hb : x b ≠ b)
    (hf : (fixed x).card ≤ 1) (s : Exchange x (x.cycleOf a) (x.cycleOf b))
    (hy : Commute y x) :
    (∃ k l : ℕ, y = x.cycleOf a ^ k * x.cycleOf b ^ l) ∨
      (∃ k l : ℕ, y = s.perm * (x.cycleOf a ^ k * x.cycleOf b ^ l)) := by
  have aux {z : Perm α} (hz : Commute z x) (hza : z a ∈ (x.cycleOf a).support) :
      ∃ k l : ℕ, z = x.cycleOf a ^ k * x.cycleOf b ^ l := by
    have hzb0 : x (z b) ≠ z b := fun h => hb ((comm_fixed hz _).mp h)
    have hza' := (mem_support_cycleOf_iff.mp hza).1
    have hzb : z b ∈ (x.cycleOf b).support := by
      rcases covers_two hAB hzb0 with h | h
      · have he := (mem_support_cycleOf_iff.mp h).1
        have he' := (sameCycle_map_iff hz).mp (hza'.symm.trans he)
        exact (hne he'.cycleOf_eq).elim
      · exact h
    obtain ⟨k, hk⟩ := sameCycle_power hza'
    obtain ⟨l, hl⟩ := sameCycle_power (mem_support_cycleOf_iff.mp hzb).1
    exact ⟨k, l, glue_two hAB hne (fun i hi => fix_small hz hf hi)
      (fun _ hi => orbit_rotation hz hk.symm (mem_support_cycleOf_iff.mp hi).1)
      (fun _ hi => orbit_rotation hz hl.symm (mem_support_cycleOf_iff.mp hi).1)⟩
  have hya : x (y a) ≠ y a := fun h => ha ((comm_fixed hy _).mp h)
  rcases covers_two hAB hya with h | h
  · exact Or.inl (aux hy h)
  · obtain ⟨k, l, hk⟩ := aux (s.comm.mul_left hy)
      (show (s.perm * y) a ∈ (x.cycleOf a).support from s.right h)
    exact Or.inr ⟨k, l, by rw [← hk, ← mul_assoc, s.invol, one_mul]⟩

private theorem two_even_rotations {A B : Perm α} (ha : orderOf A = 2) (hb : orderOf B = 2)
    (hsa : sign A = -1) (hsb : sign B = -1) {k l : ℕ}
    (hs : sign (A ^ k * B ^ l) = 1) :
    A ^ k * B ^ l = 1 ∨ A ^ k * B ^ l = A * B := by
  rw [← pow_mod_orderOf A k, ← pow_mod_orderOf B l, ha, hb] at hs ⊢
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · simp [hk, hl]
  · norm_num [hk, hl, hsb] at hs
  · norm_num [hk, hl, hsa] at hs
  · simp [hk, hl]

private theorem alt_negative_two {p : ℕ} (X : alternatingGroup α) (hp : p.Prime)
    (ho : orderOf X.val = p)
    (hm : X.val.cycleFactorsFinset.card = 2) (hf : (fixed X.val).card ≤ 1) :
    centralizerCenter X ≠ Subgroup.zpowers X := by
  classical
  let x := X.val
  obtain ⟨A, B, hABne, hAB⟩ := Finset.card_eq_two.mp hm
  have hA : A ∈ x.cycleFactorsFinset := by rw [hAB]; simp
  have hB : B ∈ x.cycleFactorsFinset := by rw [hAB]; simp
  obtain ⟨a, ha, rfl⟩ := cycle_repr hA
  obtain ⟨b, hb, rfl⟩ := cycle_repr hB
  let A := x.cycleOf a
  let B := x.cycleOf b
  have hlenA : orderOf A = p := prime_length hp ho ha
  have hlenB : orderOf B = p := prime_length hp ho hb
  obtain ⟨s⟩ := exchange ha hb hABne (hlenA.trans hlenB.symm)
  have hds : Disjoint A B := disjoint_iff_disjoint_support.mpr (distinct_disjoint hABne)
  have hsignA : sign A = -((-1 : ℤˣ) ^ p) := prime_cycle_sign hp ho ha
  have hsignB : sign B = -((-1 : ℤˣ) ^ p) := prime_cycle_sign hp ho hb
  intro he
  by_cases h2 : p = 2
  · have hs : sign s.perm = 1 := by rw [s.sign_eq, hlenA, h2]; norm_num
    have hsa : sign A = -1 := by rw [hsignA, h2]; norm_num
    have hsb : sign B = -1 := by rw [hsignB, h2]; norm_num
    have hmul : x = A * B := by
      have hh := glue_two (y := x) hAB hABne (k := 1) (l := 1)
        (fun _ h => h) (fun _ _ => by rw [pow_one]) (fun _ _ => by rw [pow_one])
      simpa [A, B] using hh
    have hcommRot {k l : ℕ} (h : sign (A ^ k * B ^ l) = 1) :
        Commute s.perm (A ^ k * B ^ l) := by
      rcases two_even_rotations (hlenA.trans h2) (hlenB.trans h2) hsa hsb h with hh | hh
      · rw [hh]
        exact Commute.one_right _
      · rw [hh, ← hmul]
        exact s.comm
    let S : alternatingGroup α := ⟨s.perm, mem_alternatingGroup.mpr hs⟩
    have hS : S ∈ centralizerCenter X := by
      apply center_alt.mpr
      refine ⟨s.comm, fun z hz hzs => ?_⟩
      rcases two_cycle_decomp hAB hABne ha hb hf s hz with ⟨k, l, hk⟩ | ⟨k, l, hk⟩
      · rw [hk]
        exact hcommRot (hk ▸ hzs)
      · have hrot : sign (A ^ k * B ^ l) = 1 := by
          simpa only [hk, Equiv.Perm.sign_mul, hs, one_mul] using hzs
        rw [hk]
        exact (Commute.refl _).mul_right (hcommRot hrot)
    rw [he] at hS
    obtain ⟨k, hk⟩ : ∃ k : ℕ, X ^ k = S := mem_powers_iff_mem_zpowers.mpr hS
    have hpw : (x ^ k) a = s.perm a :=
      DFunLike.congr_fun (congrArg Subtype.val hk) a
    have hleft := (comm_support ((cycle_comm x a).symm.pow_left k) a).mpr (self_mem_cycle ha)
    have hright := s.left (self_mem_cycle ha)
    exact Finset.disjoint_left.mp (distinct_disjoint hABne) (hpw ▸ hleft) hright
  · have hodd := (hp.odd_of_ne_two h2).neg_one_pow (α := ℤˣ)
    have hsa : sign A = 1 := by rw [hsignA, hodd, neg_neg]
    have hsb : sign B = 1 := by rw [hsignB, hodd, neg_neg]
    have hs : sign s.perm = -1 := by rw [s.sign_eq, hlenA, hodd]
    let Z : alternatingGroup α := ⟨A, mem_alternatingGroup.mpr hsa⟩
    have hZ : Z ∈ centralizerCenter X := by
      apply center_alt.mpr
      refine ⟨cycle_comm x a, fun z hz hzs => ?_⟩
      rcases two_cycle_decomp hAB hABne ha hb hf s hz with ⟨k, l, hk⟩ | ⟨k, l, hk⟩
      · rw [hk]
        exact ((Commute.refl A).pow_right k).mul_right (hds.commute.pow_right l)
      · rw [hk, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, map_pow, map_pow, hsa, hsb, hs] at hzs
        norm_num at hzs
    rw [he] at hZ
    obtain ⟨k, hk⟩ : ∃ k : ℕ, X ^ k = Z := mem_powers_iff_mem_zpowers.mpr hZ
    have hk' : x ^ k = A := congrArg Subtype.val hk
    have hbb : (x ^ k) b = (x ^ 0) b := by
      rw [hk', pow_zero, one_apply]
      exact notMem_support.mp (fun h =>
        Finset.disjoint_left.mp (distinct_disjoint hABne) h (self_mem_cycle hb))
    have hmod := point_modEq hbb
    rw [hlenB, ← hlenA] at hmod
    have hfix := apply_of_modEq hmod
    have hka : (x ^ k) a = x a := by rw [hk', cycleOf_apply_self]
    exact ha (hka.symm.trans (by simpa using hfix))

private theorem alt_negative_three {p : ℕ} (X : alternatingGroup α) (hp : p.Prime)
    (ho : orderOf X.val = p)
    (hm : X.val.cycleFactorsFinset.card = 1) (hf : (fixed X.val).card = 3) :
    centralizerCenter X ≠ Subgroup.zpowers X := by
  classical
  let x := X.val
  change x.cycleFactorsFinset.card = 1 at hm
  change (fixed x).card = 3 at hf
  have hx : sign x = 1 := mem_alternatingGroup.mp X.prop
  have hf' : Nat.card (Function.fixedPoints x) = 3 := (fixedPart_card x).trans hf
  have huniv : (Finset.univ : Finset (Function.fixedPoints x)).card = 3 := by
    simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card] using hf'
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp huniv
  let u : Perm (Function.fixedPoints x) := swap a b * swap b c
  have hu : sign u = 1 := by
    rw [show u = swap a b * swap b c from rfl, Equiv.Perm.sign_mul, sign_swap hab, sign_swap hbc]
    norm_num
  have hua : u a = b := by simp [u, mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]
  have htx : Commute (ofSubtype u) x :=
    (disjoint_iff_disjoint_support.mpr (ofSubtype_support_disjoint u)).commute
  obtain ⟨i, hi⟩ := prime_moved hp ho
  have hsame {j : α} (hj : x j ≠ j) : x.SameCycle i j := by
    apply same_of_cycle_eq hj
    have hc : x.cycleFactorsFinset.card ≤ 1 := hm.le
    exact Finset.card_le_one.mp hc _ (cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hi))
      _ (cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hj))
  let T : alternatingGroup α := ⟨ofSubtype u, mem_alternatingGroup.mpr (by simpa [sign_ofSubtype] using hu)⟩
  have hT : T ∈ centralizerCenter X := by
    apply center_alt.mpr
    refine ⟨htx, fun z hz hzs => ?_⟩
    change Commute z x at hz
    have hj : x (z i) ≠ z i := fun h => hi ((comm_fixed hz _).mp h)
    obtain ⟨k, hk⟩ := sameCycle_power (hsame hj)
    have hrot (j : α) (hj : x j ≠ j) : z j = (x ^ k) j := orbit_rotation hz hk.symm (hsame hj)
    have hv := fixedPart_sign hz hx hzs k hrot
    let U : alternatingGroup (Function.fixedPoints x) := ⟨u, mem_alternatingGroup.mpr hu⟩
    let V : alternatingGroup (Function.fixedPoints x) := ⟨fixedPart hz, mem_alternatingGroup.mpr hv⟩
    have hc := isMulCommutative_iff.mp (alternatingGroup.isMulCommutative_of_card_le_three hf'.le) U V
    have huv : Commute u (fixedPart hz) := congrArg Subtype.val hc
    change Commute (ofSubtype u) z
    rw [split_fixed hz k hrot]
    exact (htx.pow_right k).mul_right (huv.map ofSubtype)
  intro he
  rw [he] at hT
  obtain ⟨k, hk⟩ : ∃ k : ℕ, X ^ k = T := mem_powers_iff_mem_zpowers.mpr hT
  have heq : (x ^ k) a.val = ofSubtype u a.val :=
    DFunLike.congr_fun (congrArg Subtype.val hk) a.val
  rw [pow_fixed (show x a.val = a.val from a.prop), ofSubtype_apply_of_mem _ a.prop, hua] at heq
  exact hab (Subtype.ext heq)

end Perm
end OMA.Mo191347

theorem OMA.solution : type_of% @OMA.S_mo_191347.main := by
  constructor
  · intro n x
    simpa only [OMA.Mo191347.card_fixed] using OMA.Mo191347.symmetric_result x
  · intro n p x hp ho
    dsimp only
    rw [OMA.Mo191347.card_cycles, ← OMA.Mo191347.card_fixed]
    have ho' := (Subgroup.orderOf_coe x).trans ho
    constructor
    · intro h
      exact ⟨fun h₂ => OMA.Mo191347.alt_negative_two x hp ho' h₂.1 h₂.2 h,
        fun h₃ => OMA.Mo191347.alt_negative_three x hp ho' h₃.2.1 h₃.2.2 h⟩
    · rintro ⟨h₂, h₃⟩
      exact OMA.Mo191347.alt_positive x hp ho' h₂ h₃
