import OMAStatements.S_mo_310648
open OMA.S_mo_310648
open Set
open scoped BigOperators

namespace OMA.Mo310648

variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev Row (V : Type) [AddCommGroup V] [Module ℝ V] :=
  ℝ × ((V →ₗ[ℝ] ℝ) × ℝ)

def combine (n p : Row V) : (V →ₗ[ℝ] ℝ) × ℝ :=
  (p.1 • n.2.1 - n.1 • p.2.1, p.1 * n.2.2 - n.1 * p.2.2)

lemma eliminate (S : Finset (Row V)) :
    ∃ B : Bounds V, ∀ x, x ∈ feasible B ↔
      ∃ t : ℝ, ∀ q ∈ S, q.2.1 x + q.1 * t ≤ q.2.2 := by
  classical
  let N := S.filter fun q => q.1 < 0
  let P := S.filter fun q => 0 < q.1
  let Z := S.filter fun q => q.1 = 0
  let B : Bounds V := Z.image Prod.snd ∪ (N.product P).image (fun a => combine a.1 a.2)
  refine ⟨B, fun x => ?_⟩
  let bound (q : Row V) := (q.2.2 - q.2.1 x) / q.1
  have hn (q : Row V) (hq : q.1 < 0) (t : ℝ) :
      q.2.1 x + q.1 * t ≤ q.2.2 ↔ bound q ≤ t := by
    dsimp [bound]
    rw [div_le_iff_of_neg hq, mul_comm t q.1]
    constructor <;> intro h <;> linarith
  have hp (q : Row V) (hq : 0 < q.1) (t : ℝ) :
      q.2.1 x + q.1 * t ≤ q.2.2 ↔ t ≤ bound q := by
    dsimp [bound]
    rw [le_div_iff₀ hq, mul_comm t q.1]
    constructor <;> intro h <;> linarith
  have hpair (n p : Row V) (hn' : n.1 < 0) (hp' : 0 < p.1) :
      (combine n p).1 x ≤ (combine n p).2 ↔ bound n ≤ bound p := by
    dsimp [combine, bound]
    rw [le_div_iff₀ hp', div_mul_eq_mul_div, div_le_iff_of_neg hn']
    constructor <;> intro h <;> nlinarith only [h]
  constructor
  · intro hx
    have hz (q : Row V) (hq : q ∈ S) (h0 : q.1 = 0) : q.2.1 x ≤ q.2.2 :=
      hx q.2 (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, h0⟩))))
    have hc (n : Row V) (hnm : n ∈ N) (p : Row V) (hpm : p ∈ P) :
        bound n ≤ bound p := by
      apply (hpair n p (Finset.mem_filter.mp hnm).2 (Finset.mem_filter.mp hpm).2).mp
      exact hx (combine n p) (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨(n, p), Finset.mem_product.mpr ⟨hnm, hpm⟩, rfl⟩)))
    have ht : ∃ t : ℝ, (∀ n ∈ N, bound n ≤ t) ∧ (∀ p ∈ P, t ≤ bound p) := by
      by_cases hN : N.Nonempty
      · obtain ⟨n, hnm, hnmax⟩ := Finset.exists_max_image N bound hN
        exact ⟨bound n, hnmax, hc n hnm⟩
      · by_cases hP : P.Nonempty
        · obtain ⟨p, hpm, hpmin⟩ := Finset.exists_min_image P bound hP
          exact ⟨bound p, fun n hnm => (hN ⟨n, hnm⟩).elim, hpmin⟩
        · exact ⟨0, fun n hnm => (hN ⟨n, hnm⟩).elim, fun p hpm => (hP ⟨p, hpm⟩).elim⟩
    obtain ⟨t, hnt, hpt⟩ := ht
    refine ⟨t, fun q hq => ?_⟩
    rcases lt_trichotomy q.1 0 with h | h | h
    · exact (hn q h t).mpr (hnt q (Finset.mem_filter.mpr ⟨hq, h⟩))
    · simpa [h] using hz q hq h
    · exact (hp q h t).mpr (hpt q (Finset.mem_filter.mpr ⟨hq, h⟩))
  · rintro ⟨t, ht⟩ b hb
    rcases Finset.mem_union.mp hb with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hqS, hq0⟩ := Finset.mem_filter.mp hq
      simpa [hq0] using ht q hqS
    · obtain ⟨⟨n, p⟩, hnp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hnm, hpm⟩ := Finset.mem_product.mp hnp
      obtain ⟨hnS, hn0⟩ := Finset.mem_filter.mp hnm
      obtain ⟨hpS, hp0⟩ := Finset.mem_filter.mp hpm
      exact (hpair n p hn0 hp0).mpr
        (((hn n hn0 t).mp (ht n hnS)).trans ((hp p hp0 t).mp (ht p hpS)))

lemma append_ray (B : Bounds V) (v : V) :
    ∃ C : Bounds V, ∀ x, x ∈ feasible C ↔
      ∃ t : ℝ, 0 ≤ t ∧ x - t • v ∈ feasible B := by
  classical
  let row : ((V →ₗ[ℝ] ℝ) × ℝ) → Row V := fun b => (-b.1 v, b)
  let zeroRow : Row V := (-1, 0, 0)
  let S := insert zeroRow (B.image row)
  obtain ⟨C, hC⟩ := eliminate S
  refine ⟨C, fun x => (hC x).trans ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_, ?_⟩
    · have h := ht zeroRow (Finset.mem_insert_self _ _)
      simpa [zeroRow] using h
    · intro b hb
      have h := ht (row b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem row hb))
      change b.1 (x - t • v) ≤ b.2
      simpa [row, map_sub, map_smul, smul_eq_mul, sub_eq_add_neg, mul_comm] using h
  · rintro ⟨t, ht, hx⟩
    refine ⟨t, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa [zeroRow] using ht
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      have h : b.1 (x - t • v) ≤ b.2 := hx b hb
      simpa [row, map_sub, map_smul, smul_eq_mul, sub_eq_add_neg, mul_comm] using h

def proj (d : ℕ) (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj i

@[local simp] lemma proj_apply (d : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    proj d i x = x i := rfl

lemma point_bounds {d : ℕ} (y : Fin d → ℝ) :
    ∃ B : Bounds (Fin d → ℝ), ∀ x, x ∈ feasible B ↔ x = y := by
  classical
  let pos (i : Fin d) := (proj d i, y i)
  let neg (i : Fin d) := (-proj d i, -y i)
  refine ⟨Finset.univ.image pos ∪ Finset.univ.image neg, fun x => ?_⟩
  constructor
  · intro hx
    funext i
    have h₁ := hx (pos i) (Finset.mem_union.mpr (Or.inl
      (Finset.mem_image_of_mem pos (Finset.mem_univ i))))
    have h₂ := hx (neg i) (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image_of_mem neg (Finset.mem_univ i))))
    simp [pos] at h₁
    simp [neg] at h₂
    exact le_antisymm h₁ h₂
  · rintro rfl b hb
    rcases Finset.mem_union.mp hb with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      simp [pos]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      simp [neg]

lemma cone_bounds {d k : ℕ} (v : Fin k → Fin d → ℝ) (y : Fin d → ℝ) :
    ∃ B : Bounds (Fin d → ℝ), ∀ x, x ∈ feasible B ↔
      ∃ l : Fin k → ℝ, (∀ j, 0 ≤ l j) ∧ x = y + ∑ j, l j • v j := by
  induction k with
  | zero =>
    obtain ⟨B, hB⟩ := point_bounds y
    refine ⟨B, fun x => (hB x).trans ?_⟩
    simp
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih (fun i => v i.succ)
    obtain ⟨C, hC⟩ := append_ray B (v 0)
    refine ⟨C, fun x => (hC x).trans ?_⟩
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨l, hl, he⟩ := (hB _).mp hx
      refine ⟨Fin.cons t l, Fin.cases (by simpa) (fun i => by simpa using hl i), ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc
        x = (x - t • v 0) + t • v 0 := (sub_add_cancel _ _).symm
        _ = y + (t • v 0 + ∑ i : Fin k, l i • v i.succ) := by rw [he]; abel
    · rintro ⟨l, hl, he⟩
      refine ⟨l 0, hl 0, (hB _).mpr ⟨fun i => l i.succ, fun i => hl i.succ, ?_⟩⟩
      rw [Fin.sum_univ_succ] at he
      rw [he]
      abel

lemma simplex_bounds (d : ℕ) : ∃ B : Bounds (Fin d → ℝ), feasible B = simplex d := by
  classical
  let sumProj : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin d, proj d i
  let neg (i : Fin d) : ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ := (-proj d i, 0)
  refine ⟨insert (sumProj, 1) (Finset.univ.image neg), ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨fun i => ?_, ?_⟩
    · have h := hx (neg i) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem neg (Finset.mem_univ i)))
      simpa [neg] using h
    · have h := hx (sumProj, 1) (Finset.mem_insert_self _ _)
      simpa [sumProj, LinearMap.sum_apply] using h
  · rintro ⟨hn, hs⟩ b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simpa [sumProj, LinearMap.sum_apply] using hs
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      simpa [neg] using hn i

lemma uniform_step (T : Bounds V) (x w : V)
    (hslack : ∀ b ∈ T, (b.1 w = 0 ∧ b.1 x = b.2) ∨ b.1 x < b.2) :
    ∃ e : ℝ, 0 < e ∧ ∀ b ∈ T, e * |b.1 w| ≤ b.2 - b.1 x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert b S hb ih =>
    obtain ⟨e, he, hs⟩ := ih (fun c hc => hslack c (Finset.mem_insert_of_mem hc))
    have hsingle : ∃ f : ℝ, 0 < f ∧ f * |b.1 w| ≤ b.2 - b.1 x := by
      rcases hslack b (Finset.mem_insert_self _ _) with ⟨hw, hx⟩ | hx
      · exact ⟨1, zero_lt_one, by simp [hw, hx]⟩
      · let f := (b.2 - b.1 x) / (|b.1 w| + 1)
        have hd : 0 < |b.1 w| + 1 := by positivity
        have hf : 0 < f := div_pos (sub_pos.mpr hx) hd
        have heq : f * (|b.1 w| + 1) = b.2 - b.1 x :=
          div_mul_cancel₀ _ hd.ne'
        exact ⟨f, hf, by nlinarith only [heq, hf]⟩
    obtain ⟨f, hf, hfB⟩ := hsingle
    refine ⟨min e f, lt_min he hf, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans hfB
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hs c hc)

lemma extreme_of_tight (T A : Bounds V) (x : V) (hx : x ∈ feasible T)
    (hsub : A ⊆ T) (hA : tight A = {x}) :
    x ∈ (feasible T).extremePoints ℝ := by
  have hxA : x ∈ tight A := by rw [hA]; simp
  refine ⟨hx, ?_⟩
  intro u hu v hv hseg
  rw [openSegment_eq_image] at hseg
  obtain ⟨t, ht, he⟩ := hseg
  have huA : u ∈ tight A := by
    intro b hb
    have h₁ : b.1 u ≤ b.2 := hu b (hsub hb)
    have h₂ : b.1 v ≤ b.2 := hv b (hsub hb)
    have he' := congrArg (fun z => b.1 z) he
    simp only [map_add, map_smul, smul_eq_mul] at he'
    rw [hxA b hb] at he'
    exact le_antisymm h₁ (by
      by_contra! h
      have h₁' := mul_lt_mul_of_pos_left h (sub_pos.mpr ht.2)
      have h₂' := mul_le_mul_of_nonneg_left h₂ ht.1.le
      nlinarith only [he', h₁', h₂'])
  rw [hA] at huA
  exact Set.mem_singleton_iff.mp huA

lemma active_unique (T A : Bounds V) (x : V)
    (hA : ∀ b, b ∈ A ↔ b ∈ T ∧ b.1 x = b.2)
    (hx : x ∈ (feasible T).extremePoints ℝ) :
    tight A = {x} := by
  obtain ⟨hx, hext⟩ := hx
  ext z
  constructor
  · intro hz
    let w := z - x
    have hslack : ∀ b ∈ T, (b.1 w = 0 ∧ b.1 x = b.2) ∨ b.1 x < b.2 := by
      intro b hb
      by_cases he : b.1 x = b.2
      · have hz' : b.1 z = b.2 := hz b ((hA b).mpr ⟨hb, he⟩)
        exact Or.inl ⟨by simp [w, map_sub, he, hz'], he⟩
      · exact Or.inr (lt_of_le_of_ne (hx b hb) he)
    obtain ⟨e, he, hbound⟩ := uniform_step T x w hslack
    have hp : x + e • w ∈ feasible T := by
      intro b hb
      simp only [map_add, map_smul, smul_eq_mul]
      have h := (mul_le_mul_of_nonneg_left (le_abs_self (b.1 w)) he.le).trans (hbound b hb)
      linarith only [h]
    have hn : x - e • w ∈ feasible T := by
      intro b hb
      simp only [map_sub, map_smul, smul_eq_mul]
      have h := (mul_le_mul_of_nonneg_left (neg_le_abs (b.1 w)) he.le).trans (hbound b hb)
      linarith only [h]
    have hm : x ∈ openSegment ℝ (x + e • w) (x - e • w) := by
      rw [openSegment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      module
    have heq : x + e • w = x := hext hp hn hm
    have heq' : e • w = 0 := add_left_cancel (heq.trans (add_zero x).symm)
    have hw : w = 0 := (smul_eq_zero.mp heq').resolve_left he.ne'
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hw)
  · intro hz
    have he := Set.mem_singleton_iff.mp hz
    subst z
    exact fun b hb => ((hA b).mp hb).2

lemma vertices (T : Bounds V) :
    (∀ x, x ∈ (feasible T).extremePoints ℝ ↔
      x ∈ feasible T ∧ ∃ A ⊆ T, tight A = {x}) ∧
    ((feasible T).extremePoints ℝ).Finite := by
  classical
  let active (x : V) := T.filter fun b => b.1 x = b.2
  have hactive (x : V) (b : (V →ₗ[ℝ] ℝ) × ℝ) :
      b ∈ active x ↔ b ∈ T ∧ b.1 x = b.2 := Finset.mem_filter
  have hsub (x : V) : active x ⊆ T := fun b hb => ((hactive x b).mp hb).1
  have hu (x : V) (hx : x ∈ (feasible T).extremePoints ℝ) :
      tight (active x) = {x} := active_unique T (active x) x (hactive x) hx
  constructor
  · intro x
    constructor
    · intro hx
      exact ⟨hx.1, active x, hsub x, hu x hx⟩
    · rintro ⟨hx, A, hAT, hA⟩
      exact extreme_of_tight T A x hx hAT hA
  · apply Set.Finite.of_finite_image (f := active)
    · apply (Finset.finite_toSet T.powerset).subset
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.mem_powerset.mpr (hsub x)
    · intro x hx y hy he
      have hxy : ({x} : Set V) = {y} := by rw [← hu x hx, ← hu y hy, he]
      exact Set.mem_singleton_iff.mp (hxy ▸ Set.mem_singleton x)

end OMA.Mo310648

theorem OMA.solution : type_of% @OMA.S_mo_310648.main := by
  classical
  intro d k a y ha hy
  obtain ⟨B, hB⟩ := OMA.Mo310648.cone_bounds (fun j => a j - y) y
  have hBc : feasible B = translatedCone a y := Set.ext hB
  obtain ⟨S, hS⟩ := OMA.Mo310648.simplex_bounds d
  let T := S ∪ B
  have hT : feasible T = simplex d ∩ translatedCone a y := by
    rw [← hS, ← hBc]
    ext x
    constructor
    · intro hx
      exact ⟨fun b hb => hx b (Finset.mem_union.mpr (Or.inl hb)),
        fun b hb => hx b (Finset.mem_union.mpr (Or.inr hb))⟩
    · rintro ⟨hs, hc⟩ b hb
      exact (Finset.mem_union.mp hb).elim (hs b) (hc b)
  obtain ⟨he, hf⟩ := OMA.Mo310648.vertices T
  exact ⟨B, T, hBc, hT, he, hf⟩
