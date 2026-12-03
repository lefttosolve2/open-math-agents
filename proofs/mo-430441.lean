import OMAStatements.S_mo_430441

namespace OMA.Mo430441

lemma semigroup_top_of_monoid_top {T : Set ℝ} (h : AddSubmonoid.closure T = ⊤) :
    AddSubsemigroup.closure T = ⊤ := by
  have hmem (x : ℝ) : x = 0 ∨ x ∈ AddSubsemigroup.closure T := by
    have hx : x ∈ AddSubmonoid.closure T := by rw [h]; trivial
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact Or.inr (AddSubsemigroup.subset_closure hy)
    | zero => exact Or.inl rfl
    | add y z _ _ hy hz =>
      rcases hy with rfl | hy
      · simpa using hz
      rcases hz with rfl | hz
      · simpa using Or.inr (a := y = 0) hy
      exact Or.inr (add_mem hy hz)
  have hzero : (0 : ℝ) ∈ AddSubsemigroup.closure T := by
    simpa using add_mem ((hmem 1).resolve_left one_ne_zero)
      ((hmem (-1)).resolve_left (neg_ne_zero.mpr one_ne_zero))
  apply top_unique
  intro x _
  rcases hmem x with rfl | hx
  · exact hzero
  · exact hx

def rationalCone (T : Set ℝ) : AddSubmonoid ℝ where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubmonoid.closure T}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [nsmul_add]
    apply add_mem
    · rw [mul_nsmul]
      exact nsmul_mem hx m
    · rw [Nat.mul_comm, mul_nsmul]
      exact nsmul_mem hy n

lemma mem_rationalCone {T : Set ℝ} {x : ℝ} (hx : x ∈ AddSubmonoid.closure T) :
    x ∈ rationalCone T :=
  ⟨1, Nat.one_pos, by simpa using hx⟩

lemma indispensable {S : Set ℝ} (hS : AddSubsemigroup.closure S = ⊤)
    (hmin : ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤)
    {s : ℝ} (hs : s ∈ S) : s ∉ rationalCone (S \ {s}) := by
  rintro ⟨n, hn, hns⟩
  apply hmin (S \ {s})
  · exact Set.ssubset_iff_exists.mpr
      ⟨fun _ hx => hx.1, s, hs, fun hx => hx.2 rfl⟩
  apply semigroup_top_of_monoid_top
  apply top_unique
  intro x _
  have hscaled (y : ℝ) : n • y ∈ AddSubmonoid.closure (S \ {s}) := by
    refine AddSubsemigroup.dense_induction S hS ?_ ?_ y
    · intro t ht
      by_cases h : t = s
      · simpa [h] using hns
      · have ht' : t ∈ S \ {s} := ⟨ht, h⟩
        exact nsmul_mem (AddSubmonoid.subset_closure ht') n
    · intro a b ha hb
      rw [nsmul_add]
      exact add_mem ha hb
  have he : n • (x / (n : ℝ)) = x := by
    rw [nsmul_eq_mul, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr hn.ne'
  rw [← he]
  exact hscaled _

lemma group_closure_remove_one {T : Set ℝ} {s : ℝ}
    (h : AddSubgroup.closure (insert s T) = ⊤) : AddSubgroup.closure T = ⊤ := by
  let H := AddSubgroup.closure T
  have hex (x : ℝ) : ∃ k : ℤ, ∃ y ∈ H, k • s + y = x := by
    have hx : x ∈ AddSubgroup.closure (insert s T) := by rw [h]; trivial
    rw [← Set.singleton_union, AddSubgroup.closure_union,
      ← AddSubgroup.zmultiples_eq_closure] at hx
    obtain ⟨z, hz, y, hy, he⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨k, y, hy, he⟩
  obtain ⟨k, y, hy, he⟩ := hex (s / 2)
  let n : ℤ := 1 - 2 * k
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hns : n • s ∈ H := by
    have he' : n • s = 2 • y := by
      simp only [zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at he ⊢
      push_cast [n]
      linarith only [he]
    rw [he']
    exact H.nsmul_mem hy 2
  obtain ⟨l, z, hz, hez⟩ := hex (s / (n : ℝ))
  have hsz : n • (s / (n : ℝ)) = s := by
    rw [zsmul_eq_mul, mul_div_cancel₀]
    exact Int.cast_ne_zero.mpr hn
  have hs : s ∈ H := by
    rw [← hsz, ← hez, smul_add, ← mul_zsmul, mul_comm, mul_zsmul]
    exact H.add_mem (H.zsmul_mem hns l) (H.zsmul_mem hz n)
  apply top_unique
  intro x _
  obtain ⟨m, v, hv, rfl⟩ := hex x
  exact H.add_mem (H.zsmul_mem hs m) hv

lemma group_closure_remove_finite {S : Set ℝ} (hS : AddSubgroup.closure S = ⊤)
    (F : Finset ℝ) : AddSubgroup.closure (S \ (F : Set ℝ)) = ⊤ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hS
  | insert s F _ ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, Set.union_comm ({s} : Set ℝ),
      ← Set.sdiff_sdiff]
    by_cases hs : s ∈ S \ (F : Set ℝ)
    · apply group_closure_remove_one (s := s)
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs]
    · have he : (S \ (F : Set ℝ)) \ {s} = S \ (F : Set ℝ) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨And.left, fun hx => ⟨hx, fun h => hs (h ▸ hx)⟩⟩
      rw [he]
      exact ih

lemma difference_of_monoid_mem {T : Set ℝ} {x : ℝ} (hx : x ∈ AddSubgroup.closure T) :
    ∃ a ∈ AddSubmonoid.closure T, ∃ b ∈ AddSubmonoid.closure T, a - b = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact ⟨y, AddSubmonoid.subset_closure hy, 0, zero_mem _, sub_zero y⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, sub_self 0⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz
    exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd, by ring⟩
  | neg y _ hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    exact ⟨b, hb, a, ha, by ring⟩

lemma positive_coefficients {S : Set ℝ} (hS : AddSubsemigroup.closure S = ⊤) (x : ℝ) :
    ∃ c : ℝ →₀ ℕ, c.support.Nonempty ∧ (↑c.support : Set ℝ) ⊆ S ∧
      Finsupp.linearCombination ℕ (id : ℝ → ℝ) c = x := by
  classical
  refine AddSubsemigroup.dense_induction S hS ?_ ?_ x
  · intro s hs
    refine ⟨Finsupp.single s 1, ?_, ?_, ?_⟩
    · simp [Finsupp.support_single]
    · simpa [Finsupp.support_single] using hs
    · simp
  · intro y z hy hz
    obtain ⟨c, hcn, hc, hy⟩ := hy
    obtain ⟨d, _, hd, hz⟩ := hz
    refine ⟨c + d, ?_, ?_, by rw [map_add, hy, hz]⟩
    · obtain ⟨t, ht⟩ := hcn
      refine ⟨t, Finsupp.mem_support_iff.mpr ?_⟩
      have hct := Finsupp.mem_support_iff.mp ht
      simp only [Finsupp.add_apply]
      omega
    · intro t ht
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with ht | ht
      · exact hc ht
      · exact hd ht

lemma scaled_mem_remove_one {S : Set ℝ} (hS : AddSubsemigroup.closure S = ⊤)
    {r : ℝ →₀ ℕ} (hrn : r.support.Nonempty)
    (hrz : Finsupp.linearCombination ℕ (id : ℝ → ℝ) r = 0) (x : ℝ) :
    ∃ s ∈ r.support, ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubmonoid.closure (S \ {s}) := by
  classical
  obtain ⟨c, _, hc, hcx⟩ := positive_coefficients hS x
  obtain ⟨s, hs, hmin⟩ :=
    Finset.exists_min_image r.support (fun t => (c t : ℝ) / (r t : ℝ)) hrn
  have hrpos (t : ℝ) (ht : t ∈ r.support) : 0 < r t :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
  have hle : c s • r ≤ r s • c := by
    apply Finsupp.le_def.mpr
    intro t
    simp only [Finsupp.nsmul_apply, nsmul_eq_mul]
    change c s * r t ≤ r s * c t
    by_cases ht : t ∈ r.support
    · have h := (div_le_div_iff₀ (by exact_mod_cast hrpos s hs)
          (by exact_mod_cast hrpos t ht)).mp (hmin t ht)
      rw [mul_comm (r s) (c t)]
      exact_mod_cast h
    · rw [Finsupp.notMem_support_iff.mp ht, mul_zero]
      exact Nat.zero_le _
  let d := r s • c - c s • r
  have hds : d s = 0 := by
    simp [d, Finsupp.tsub_apply, Finsupp.nsmul_apply, mul_comm]
  have hdS : (↑d.support : Set ℝ) ⊆ S \ {s} := by
    intro t ht
    have hdt : d t ≠ 0 := Finsupp.mem_support_iff.mp ht
    refine ⟨hc (Finsupp.mem_support_iff.mpr ?_), fun h => hdt (h ▸ hds)⟩
    intro htc
    apply hdt
    simp [d, Finsupp.tsub_apply, Finsupp.nsmul_apply, htc]
  let ev := Finsupp.linearCombination ℕ (id : ℝ → ℝ)
  have he := congrArg ev (tsub_add_cancel_of_le hle)
  change ev (d + c s • r) = ev (r s • c) at he
  rw [map_add, map_nsmul, map_nsmul, hrz, hcx, nsmul_zero, add_zero] at he
  refine ⟨s, hs, r s, hrpos s hs, ?_⟩
  rw [← he]
  change Finsupp.linearCombination ℕ (id : ℝ → ℝ) d ∈ _
  rw [Finsupp.linearCombination_apply]
  exact AddSubmonoid.sum_mem _ (fun t ht =>
    nsmul_mem (AddSubmonoid.subset_closure (hdS ht)) (d t))

end OMA.Mo430441

open OMA.Mo430441

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430441.main) := by
  classical
  rintro ⟨S, hS, hmin⟩
  obtain ⟨r, hrn, hrS, hrz⟩ := positive_coefficients hS 0
  let F := r.support
  let T := S \ (F : Set ℝ)
  have hg : AddSubgroup.closure S = ⊤ := by
    apply top_unique
    intro x _
    exact AddSubsemigroup.dense_induction S hS
      (fun _ ht => AddSubgroup.subset_closure ht) (fun _ _ => add_mem) x
  have hT : AddSubgroup.closure T = ⊤ := group_closure_remove_finite hg F
  have hdiff (i : F) : ∃ a ∈ AddSubmonoid.closure T,
      ∃ b ∈ AddSubmonoid.closure T, a - b = (i : ℝ) := by
    apply difference_of_monoid_mem
    rw [hT]
    trivial
  choose a ha b hb hab using hdiff
  let B : ℝ := ∑ i : F, b i
  obtain ⟨s, hs, n, hn, hneg⟩ := scaled_mem_remove_one hS hrn hrz (-B)
  let i : F := ⟨s, hs⟩
  have hsub : T ⊆ S \ {s} := by
    intro t ht
    exact ⟨ht.1, fun he => ht.2 (he.symm ▸ hs)⟩
  have hsum := Finset.sum_erase_add Finset.univ b (Finset.mem_univ i)
  have hsB : s + B ∈ AddSubmonoid.closure T := by
    have he : s + B = a i + ∑ j ∈ Finset.univ.erase i, b j := by
      have hi : a i - b i = s := hab i
      change (∑ j ∈ Finset.univ.erase i, b j) + b i = B at hsum
      linarith only [hi, hsum]
    rw [he]
    exact add_mem (ha i) (AddSubmonoid.sum_mem _ (fun j _ => hb j))
  have hcpos : s + B ∈ rationalCone (S \ {s}) :=
    mem_rationalCone (AddSubmonoid.closure_mono hsub hsB)
  have hcneg : -B ∈ rationalCone (S \ {s}) := ⟨n, hn, hneg⟩
  have hc : s ∈ rationalCone (S \ {s}) := by
    simpa using add_mem hcpos hcneg
  exact indispensable hS hmin (hrS hs) hc
