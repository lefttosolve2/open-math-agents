import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cyclic restricted sumset bound (Pokrovskiy Claim 5.10)

We prove `H1` of the Pokrovskiy reduction for the Manickam-Miklos-Singhi
conjecture: if `A, B ⊆ Fin k` each cover every antipodal pair `{u, -u}` and
`S ⊆ A ×ˢ B` omits at most `k^2 / 10000` pairs, then the restricted sumset
`U = {a + b | (a, b) ∈ S}` has cardinality at least `3k / 5`.

Assuming `5 * |U| < 3 * k`, we apply Markov to the representation count `r(x)`
over `Uᶜ`, obtaining a dense set `X ⊆ Uᶜ` (`|X| > 19k / 50`) on which `x - B`
is close to `Aᶜ` in symmetric difference. Thus the difference set `T₀ = X - X`
and its sumset `H = T₀ + T₀` consist of small-shift approximate periods of `B`.
Double-counting total translate distance forces `2 * |H| ≤ k`, so
`2 * |T₀ + T₀| < 3 * |T₀|`, which by the 3/2 Freiman lemma forces `H` to be an
additive subgroup of `Fin k`. Lagrange's theorem forces `H` to have index 2,
and summing the translate distance over `H` contradicts the antipodal overlap
bound on `B`.
-/


open Finset

private lemma q1 {α : Type*} [DecidableEq α] (s t : Finset α) :
    (symmDiff s t).card = (s \ t).card + (t \ s).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

private lemma q2 {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (symmDiff s u).card ≤ (symmDiff s t).card + (symmDiff t u).card := by
  calc
    (symmDiff s u).card ≤ (symmDiff s t ∪ symmDiff t u).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      tauto
    _ ≤ (symmDiff s t).card + (symmDiff t u).card := Finset.card_union_le _ _

private lemma q3 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s t : Finset α) {f : α → β} (hf : Function.Injective f) :
    (symmDiff (s.image f) (t.image f)).card = (symmDiff s t).card := by
  have h : symmDiff (s.image f) (t.image f) = (symmDiff s t).image f := by
    ext y
    simp only [Finset.mem_symmDiff, Finset.mem_image]
    constructor
    · rintro (⟨⟨x, hx, rfl⟩, z111⟩ | ⟨⟨x, hx, rfl⟩, z110⟩)
      · exact ⟨x, Or.inl ⟨hx, fun z28 => z111 ⟨x, z28, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hx, fun z27 => z110 ⟨x, z27, rfl⟩⟩, rfl⟩
    · rintro ⟨x, (⟨z27, z28⟩ | ⟨z28, z27⟩), rfl⟩
      · left
        refine ⟨⟨x, z27, rfl⟩, ?_⟩
        rintro ⟨x', z50, heq⟩
        exact z28 (hf heq ▸ z50)
      · right
        refine ⟨⟨x, z28, rfl⟩, ?_⟩
        rintro ⟨x', z50, heq⟩
        exact z27 (hf heq ▸ z50)
  rw [h, Finset.card_image_of_injective _ hf]

private lemma q4 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hcard : s.card = t.card) :
    (symmDiff s t).card = 2 * (s \ t).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at h2
  rw [q1]
  omega

private lemma q5 {k : ℕ} [NeZero k] (B F : Finset (Fin k)) :
    ∑ z ∈ F, (B \ B.image (· + z)).card =
      ∑ u ∈ B, (F.image (fun z => u - z) \ B).card := by
  have z62 : ∀ z : Fin k,
      (B \ B.image (· + z)).card = ∑ u ∈ B, if u - z ∉ B then 1 else 0 := by
    intro z
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hu, z88⟩
      refine ⟨hu, fun z0 => z88 ⟨u - z, z0, sub_add_cancel u z⟩⟩
    · rintro ⟨hu, z0⟩
      refine ⟨hu, ?_⟩
      rintro ⟨b, hb, rfl⟩
      exact z0 (by simpa using hb)
  simp_rw [z62]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun z _ => u - z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter] at hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨z, hz.1, rfl⟩, hz.2⟩
  · intro z₁ _ z₂ _ h
    simpa using congrArg (fun w => u - w) h
  · intro w hw
    obtain ⟨z67, hwnot⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp z67
    exact ⟨z, Finset.mem_filter.mpr ⟨hzF, hwnot⟩, rfl⟩

private lemma q6 {k : ℕ} [NeZero k] (B : Finset (Fin k))
    (hB : ∀ u, u ∈ B ∨ -u ∈ B) :
    2 * B.card = k + (B ∩ B.image (- ·)).card := by
  have z2 : B ∪ B.image (- ·) = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases hB u with hu | z112
    · exact Or.inl hu
    · exact Or.inr ⟨-u, z112, neg_neg u⟩
  have z30 : (B.image (- ·)).card = B.card :=
    Finset.card_image_of_injective B neg_injective
  have z106 := Finset.card_union_add_card_inter B (B.image (- ·))
  rw [z2, Finset.card_univ, Fintype.card_fin, z30] at z106
  omega

private lemma q7 (k : ℕ) [NeZero k] (A B : Finset (Fin k))
    (S : Finset (Fin k × Fin k))
    (hS : S ⊆ A ×ˢ B)
    (hA : ∀ u, u ∈ A ∨ -u ∈ A)
    (hB : ∀ u, u ∈ B ∨ -u ∈ B)
    (hE : 10000 * (A ×ˢ B \ S).card ≤ k ^ 2) :
    3 * k ≤ 5 * (S.image (fun p => p.1 + p.2)).card := by
  classical
  have z59 : 0 < k := NeZero.pos k
  by_contra z70
  have z70 : 5 * (S.image (fun p => p.1 + p.2)).card < 3 * k := Nat.lt_of_not_ge z70
  set U := S.image (fun p => p.1 + p.2)
  set E := A ×ˢ B \ S
  have z100 : k ≤ 2 * A.card := by
    have := q6 A hA
    omega
  have z101 : 2 * B.card = k + (B ∩ B.image (- ·)).card := q6 B hB
  have z37 : k ≤ 2 * B.card := by omega
  -- Step 1: Representation count r x
  let r : Fin k → ℕ := fun x => (A ∩ B.image (fun b => x - b)).card
  have z47 : ∑ x ∈ Uᶜ, r x ≤ E.card := by
    have z38 : E.card = ∑ x : Fin k, (E.filter (fun p => p.1 + p.2 = x)).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin k × Fin k => p.1 + p.2)
        (s := E) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      exact this
    calc
      ∑ x ∈ Uᶜ, r x ≤ ∑ x ∈ Uᶜ, (E.filter (fun p => p.1 + p.2 = x)).card := by
        apply Finset.sum_le_sum
        intro x hx
        have z118 : x ∉ U := Finset.mem_compl.mp hx
        refine Finset.card_le_card_of_injOn (fun a => (a, x - a)) ?_ ?_
        · intro a ha
          obtain ⟨z104, haB⟩ := Finset.mem_inter.mp ha
          obtain ⟨b, hbB, hba⟩ := Finset.mem_image.mp haB
          have z119 : x - a = b := by
            rw [← hba]
            abel
          have z43 : (a, x - a) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨z104, z119 ▸ hbB⟩
          have z32 : a + (x - a) = x := add_sub_cancel a x
          have z61 : (a, x - a) ∉ S := fun z60 =>
            z118 (Finset.mem_image.mpr ⟨(a, x - a), z60, z32⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨z43, z61⟩, z32⟩
        · intro a₁ _ a₂ _ h
          exact (Prod.mk.inj h).1
      _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin k)), (E.filter (fun p => p.1 + p.2 = x)).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = E.card := z38.symm
  -- Step 2: Markov on X = Uᶜ.filter (200 * r x ≤ k)
  let X := Uᶜ.filter (fun x => 200 * r x ≤ k)
  have z131 : 50 * (Uᶜ \ X).card < k := by
    by_cases z19 : (Uᶜ \ X).Nonempty
    · have z36 : (Uᶜ \ X).card * k < 200 * E.card := by
        calc
          (Uᶜ \ X).card * k = ∑ _x ∈ Uᶜ \ X, k := by simp
          _ < ∑ x ∈ Uᶜ \ X, 200 * r x := by
            apply Finset.sum_lt_sum_of_nonempty z19
            intro x hx
            have z94 : x ∈ Uᶜ := (Finset.mem_sdiff.mp hx).1
            have z51 : x ∉ X := (Finset.mem_sdiff.mp hx).2
            have z136 : ¬ (200 * r x ≤ k) := fun z5 =>
              z51 (Finset.mem_filter.mpr ⟨z94, z5⟩)
            omega
          _ = 200 * ∑ x ∈ Uᶜ \ X, r x := by rw [← Finset.mul_sum]
          _ ≤ 200 * ∑ x ∈ Uᶜ, r x :=
            Nat.mul_le_mul_left 200 (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
          _ ≤ 200 * E.card := Nat.mul_le_mul_left 200 z47
      have z15 : 50 * (Uᶜ \ X).card * k < k * k := by
        calc
          50 * (Uᶜ \ X).card * k = 50 * ((Uᶜ \ X).card * k) := by ring
          _ < 50 * (200 * E.card) := Nat.mul_lt_mul_of_pos_left z36 (by norm_num)
          _ = 10000 * E.card := by ring
          _ ≤ k ^ 2 := hE
          _ = k * k := by ring
      exact Nat.lt_of_mul_lt_mul_right z15
    · rw [Finset.not_nonempty_iff_eq_empty.mp z19, Finset.card_empty]
      omega
  have z78 : Uᶜ.card + U.card = k := by
    have := Finset.card_compl_add_card U
    simpa [Fintype.card_fin] using this
  have z81 : X.card + (Uᶜ \ X).card = Uᶜ.card := by
    have z0 : X ⊆ Uᶜ := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card z0
    omega
  have z79 : 19 * k < 50 * X.card := by omega
  have z54 : X.Nonempty := Finset.card_pos.mp (by omega)
  -- Step 3: Upper bounds on A.card, B.card, and antipodal overlap of B
  obtain ⟨x₀, hx₀⟩ := z54
  have z140 : 200 * r x₀ ≤ k := (Finset.mem_filter.mp hx₀).2
  have z68 : A.card + B.card ≤ k + r x₀ := by
    let B₀ := B.image (fun b => x₀ - b)
    have z96 : B₀.card = B.card :=
      Finset.card_image_of_injective B (fun a b h => by simpa using congrArg (x₀ - ·) h)
    have z26 := Finset.card_union_add_card_inter A B₀
    have z5 : (A ∪ B₀).card ≤ k := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B₀)
    have z130 : (A ∩ B₀).card = r x₀ := rfl
    omega
  have z72 : 200 * B.card ≤ 101 * k := by omega
  have z52 : 100 * (B ∩ B.image (- ·)).card ≤ k := by omega
  -- Step 4: Symmetric difference distance d t
  let d : Fin k → ℕ := fun t => (symmDiff B (B.image (· + t))).card
  have z24 : ∀ s t : Fin k, d (s + t) ≤ d s + d t := by
    intro s t
    have z57 : B.image (· + (s + t)) = (B.image (· + t)).image (· + s) := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b + t, ⟨b, hb, rfl⟩, by abel⟩
      · rintro ⟨w, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, by abel⟩
    calc
      d (s + t) = (symmDiff B (B.image (· + (s + t)))).card := rfl
      _ ≤ (symmDiff B (B.image (· + s))).card +
          (symmDiff (B.image (· + s)) (B.image (· + (s + t)))).card :=
        q2 _ _ _
      _ = d s + (symmDiff (B.image (· + s)) ((B.image (· + t)).image (· + s))).card := by
        rw [z57]
      _ = d s + d t := by
        rw [q3 B (B.image (· + t)) (add_left_injective s)]
  have z20 : ∀ x ∈ X, 100 * (symmDiff Aᶜ (B.image (fun b => x - b))).card ≤ k := by
    intro x hx
    have z139 : 200 * r x ≤ k := (Finset.mem_filter.mp hx).2
    let Bx := B.image (fun b => x - b)
    have z73 : Bx.card = B.card :=
      Finset.card_image_of_injective B (fun a b h => by simpa using congrArg (x - ·) h)
    have z22 : Bx \ Aᶜ = A ∩ Bx := by
      ext u
      simp [and_comm]
    have h1 := Finset.card_sdiff_add_card_inter Aᶜ Bx
    have h2 := Finset.card_sdiff_add_card_inter Bx Aᶜ
    rw [Finset.inter_comm] at h2
    have z135 : Aᶜ.card + A.card = k := by
      have := Finset.card_compl_add_card A
      simpa [Fintype.card_fin] using this
    have z33 : (Bx \ Aᶜ).card = r x := by
      rw [z22]
    have z133 := q1 Aᶜ Bx
    change 100 * (symmDiff Aᶜ Bx).card ≤ k
    omega
  have z23 : ∀ x ∈ X, ∀ y ∈ X, 50 * d (x - y) ≤ k := by
    intro x hx y hy
    let Bx := B.image (fun b => x - b)
    let By := B.image (fun b => y - b)
    have z92 : (symmDiff Bx By).card ≤
        (symmDiff Bx Aᶜ).card + (symmDiff Aᶜ By).card :=
      q2 Bx Aᶜ By
    have z56 : symmDiff Bx Aᶜ = symmDiff Aᶜ Bx := symmDiff_comm Bx Aᶜ
    have h1 : 100 * (symmDiff Aᶜ Bx).card ≤ k := z20 x hx
    have h2 : 100 * (symmDiff Aᶜ By).card ≤ k := z20 y hy
    have z107 : Bx.image (fun u => x - u) = B := by
      ext w
      simp only [Bx, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨b, hb, rfl⟩, rfl⟩
        simpa [sub_sub_cancel] using hb
      · intro hw
        exact ⟨x - w, ⟨w, hw, rfl⟩, sub_sub_cancel x w⟩
    have z108 : By.image (fun u => x - u) = B.image (· + (x - y)) := by
      ext w
      simp only [By, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, by abel⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨y - b, ⟨b, hb, rfl⟩, by abel⟩
    have z126 : d (x - y) = (symmDiff Bx By).card := by
      have z87 : Function.Injective (fun u : Fin k => x - u) :=
        fun a b h => by simpa using congrArg (x - ·) h
      have := q3 Bx By z87
      rw [z107, z108] at this
      exact this
    rw [z56] at z92
    omega
  -- Step 5: T₀ = X - X and H = T₀ + T₀
  let T₀ := (X ×ˢ X).image (fun p => p.1 - p.2)
  let H := (T₀ ×ˢ T₀).image (fun p => p.1 + p.2)
  have z13 : (0 : Fin k) ∈ T₀ :=
    Finset.mem_image.mpr ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hx₀, hx₀⟩, sub_self x₀⟩
  have z18 : ∀ t ∈ T₀, -t ∈ T₀ := by
    intro t ht
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by abel⟩
  have z9 : T₀ ⊆ H := by
    intro t ht
    exact Finset.mem_image.mpr ⟨(t, 0), Finset.mem_product.mpr ⟨ht, z13⟩, add_zero t⟩
  have z80 : X.card ≤ T₀.card := by
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
    · intro x hx
      exact Finset.mem_image.mpr ⟨(x, x₀), Finset.mem_product.mpr ⟨hx, hx₀⟩, rfl⟩
    · intro x₁ _ x₂ _ h
      simpa using congrArg (· + x₀) h
  have z69 : 19 * k < 50 * T₀.card := by omega
  have z74 : 19 * k < 50 * H.card := by
    have := Finset.card_le_card z9
    omega
  have z31 : ∀ t ∈ T₀, 50 * d t ≤ k := by
    intro t ht
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact z23 x hx y hy
  have z29 : ∀ h ∈ H, 25 * d h ≤ k := by
    intro h hh
    obtain ⟨⟨t₁, t₂⟩, ht, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_product.mp ht
    have h1 := z31 t₁ ht₁
    have h2 := z31 t₂ ht₂
    have h3 := z24 t₁ t₂
    dsimp only
    omega
  -- Step 6: Prove 2 * H.card ≤ k by summing d z over all z : Fin k
  have z10 : ∀ z : Fin k, d z = 2 * (B \ B.image (· + z)).card := by
    intro z
    exact q4
      (Finset.card_image_of_injective B (add_left_injective z)).symm
  have z53 : 2 * H.card ≤ k := by
    by_contra z39
    have z39 : k < 2 * H.card := Nat.lt_of_not_ge z39
    have z40 : ∀ z : Fin k, 25 * d z ≤ 2 * k := by
      intro z
      let Hz := H.image (fun h => z - h)
      have z75 : Hz.card = H.card :=
        Finset.card_image_of_injective H (fun a b h => by simpa using congrArg (z - ·) h)
      have z25 : (H ∩ Hz).Nonempty := by
        have z26 := Finset.card_union_add_card_inter H Hz
        have z5 : (H ∪ Hz).card ≤ k := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (H ∪ Hz)
        exact Finset.card_pos.mp (by omega)
      obtain ⟨h₁, hh₁⟩ := z25
      obtain ⟨z86, hh₁Hz⟩ := Finset.mem_inter.mp hh₁
      obtain ⟨h₂, hh₂H, heq⟩ := Finset.mem_image.mp hh₁Hz
      have hz : z = h₁ + h₂ := by
        rw [← heq]
        abel
      have h1 := z29 h₁ z86
      have h2 := z29 h₂ hh₂H
      have h3 := z24 h₁ h₂
      rw [hz]
      omega
    have z21 : ∑ z : Fin k, d z = 2 * B.card * (k - B.card) := by
      calc
        ∑ z : Fin k, d z = ∑ z : Fin k, 2 * (B \ B.image (· + z)).card := by
          simp_rw [z10]
        _ = 2 * ∑ z ∈ (Finset.univ : Finset (Fin k)), (B \ B.image (· + z)).card := by
          rw [← Finset.mul_sum]
        _ = 2 * ∑ u ∈ B, ((Finset.univ : Finset (Fin k)).image (fun z => u - z) \ B).card := by
          rw [q5]
        _ = 2 * ∑ _u ∈ B, (k - B.card) := by
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          have z14 : (Finset.univ : Finset (Fin k)).image (fun z => u - z) = Finset.univ := by
            ext w
            simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
            exact ⟨u - w, sub_sub_cancel u w⟩
          rw [z14, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        _ = 2 * B.card * (k - B.card) := by
          simp [mul_assoc]
    have z66 : 25 * ∑ z : Fin k, d z ≤ 2 * k ^ 2 := by
      calc
        25 * ∑ z : Fin k, d z = ∑ z : Fin k, 25 * d z := by rw [Finset.mul_sum]
        _ ≤ ∑ _z : Fin k, (2 * k) := Finset.sum_le_sum fun z _ => z40 z
        _ = 2 * k ^ 2 := by
          simp [Fintype.card_fin]
          ring
    have z95 : B.card ≤ k := by
      simpa [Fintype.card_fin] using Finset.card_le_univ B
    have z65 : 99 * k ^ 2 ≤ 200 * ∑ z : Fin k, d z := by
      rw [z21]
      have h1 : k ≤ 2 * B.card := z37
      have h2 : 99 * k ≤ 200 * (k - B.card) := by omega
      have z15 := Nat.mul_le_mul h1 h2
      calc
        99 * k ^ 2 = k * (99 * k) := by ring
        _ ≤ (2 * B.card) * (200 * (k - B.card)) := z15
        _ = 200 * (2 * B.card * (k - B.card)) := by ring
    have z137 : 0 < k ^ 2 := Nat.pow_pos z59
    omega
  -- Step 7 & 8: Freiman 3/2 lemma => H is an additive subgroup of Fin k
  have z134 : 2 * H.card < 3 * T₀.card := by omega
  have z1 : ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H := by
    have z6 : ∀ x ∈ H, T₀.card < 2 * (T₀ ∩ T₀.image (· + x)).card := by
      intro x hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have z109 : -b ∈ T₀ := z18 b hb
      let Sa := T₀.image (· + a)
      let Sb := T₀.image (· + (-b))
      have z34 : Sa ⊆ H := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_image.mpr ⟨(t, a), Finset.mem_product.mpr ⟨ht, ha⟩, rfl⟩
      have z35 : Sb ⊆ H := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_image.mpr ⟨(t, -b), Finset.mem_product.mpr ⟨ht, z109⟩, rfl⟩
      have z76 : Sa.card = T₀.card :=
        Finset.card_image_of_injective T₀ (add_left_injective a)
      have z77 : Sb.card = T₀.card :=
        Finset.card_image_of_injective T₀ (add_left_injective (-b))
      have z26 := Finset.card_union_add_card_inter Sa Sb
      have z5 : (Sa ∪ Sb).card ≤ H.card := Finset.card_le_card (Finset.union_subset z34 z35)
      have z132 : (Sa ∩ Sb).card = (T₀ ∩ T₀.image (· + (a + b))).card := by
        refine Finset.card_bij (fun w _ => w + b) ?_ ?_ ?_
        · intro w hw
          obtain ⟨z115, hwb⟩ := Finset.mem_inter.mp hw
          obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp z115
          obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hwb
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · have : t₁ + a + b = t₂ := by
              rw [← heq]
              abel
            exact this ▸ ht₂
          · exact Finset.mem_image.mpr ⟨t₁, ht₁, by abel⟩
        · intro w₁ _ w₂ _ h
          exact add_right_cancel h
        · intro z hz
          obtain ⟨z120, hzimg⟩ := Finset.mem_inter.mp hz
          obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hzimg
          refine ⟨t₁ + a, Finset.mem_inter.mpr ⟨?_, ?_⟩, by abel⟩
          · exact Finset.mem_image.mpr ⟨t₁, ht₁, rfl⟩
          · exact Finset.mem_image.mpr ⟨t₁ + (a + b), z120, by abel⟩
      dsimp only
      omega
    intro x hx y hy
    let Sx := T₀ ∩ T₀.image (· + x)
    let Sy := T₀ ∩ T₀.image (· + y)
    have h1 : T₀.card < 2 * Sx.card := z6 x hx
    have h2 : T₀.card < 2 * Sy.card := z6 y hy
    have z26 := Finset.card_union_add_card_inter Sx Sy
    have z5 : (Sx ∪ Sy).card ≤ T₀.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have z19 : (Sx ∩ Sy).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := z19
    obtain ⟨z121, hzy⟩ := Finset.mem_inter.mp hz
    obtain ⟨t₁, ht₁, heq₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp z121).2
    obtain ⟨t₂, ht₂, heq₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hzy).2
    have hxy : x - y = t₂ + (-t₁) := by
      have z98 : x = z - t₁ := eq_sub_of_add_eq' heq₁
      have z99 : y = z - t₂ := eq_sub_of_add_eq' heq₂
      rw [z98, z99]
      abel
    rw [hxy]
    exact Finset.mem_image.mpr ⟨(t₂, -t₁), Finset.mem_product.mpr ⟨ht₂, z18 t₁ ht₁⟩, rfl⟩
  have z7 : (0 : Fin k) ∈ H := z9 z13
  have z12 : ∀ x ∈ H, -x ∈ H := by
    intro x hx
    simpa using z1 0 z7 x hx
  have z11 : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := by
    intro x hx y hy
    simpa using z1 x hx (-y) (z12 y hy)
  -- Step 9: Lagrange's theorem (direct coset partition) gives 2 * H.card = k
  have z85 : H.card ∣ k := by
    let C : Finset (Finset (Fin k)) := Finset.univ.image (fun x => H.image (x + ·))
    have z4 : (C : Set (Finset (Fin k))).PairwiseDisjoint id := by
      intro S₁ z102 S₂ z103 z19
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp z102
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp z103
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro w z116 z117
      apply z19
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp z116
      obtain ⟨h₂, hh₂, heq⟩ := Finset.mem_image.mp z117
      ext u
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨h₂ + (h - h₁), z11 h₂ hh₂ (h - h₁) (z1 h hh h₁ hh₁), ?_⟩
        have hx : x₁ = x₂ + h₂ - h₁ := by
          rw [heq]
          abel
        rw [hx]
        abel
      · rintro ⟨h, hh, rfl⟩
        refine ⟨h₁ + (h - h₂), z11 h₁ hh₁ (h - h₂) (z1 h hh h₂ hh₂), ?_⟩
        have hx : x₂ = x₁ + h₁ - h₂ := by
          rw [← heq]
          abel
        rw [hx]
        abel
    have z105 : C.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id]
      exact ⟨H.image (x + ·), Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩,
        Finset.mem_image.mpr ⟨0, z7, add_zero x⟩⟩
    have z16 : ∀ S ∈ C, S.card = H.card := by
      intro S hS
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.card_image_of_injective H (fun _ _ h => add_left_cancel h)
    have z91 : k = C.card * H.card := by
      calc
        k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (C.biUnion id).card := by rw [z105]
        _ = ∑ S ∈ C, S.card := Finset.card_biUnion z4
        _ = ∑ _S ∈ C, H.card := Finset.sum_congr rfl z16
        _ = C.card * H.card := by simp
    exact ⟨C.card, z91.trans (mul_comm _ _)⟩
  obtain ⟨q, hq⟩ := z85
  set m := H.card
  have z41 : 0 < m := Finset.card_pos.mpr ⟨0, z7⟩
  have z114 : q = 2 := by
    have z128 : 2 ≤ q := by
      by_contra hlt2
      have : q ≤ 1 := by omega
      have : m * q ≤ m * 1 := Nat.mul_le_mul_left m this
      omega
    have z129 : q ≤ 2 := by
      by_contra hgt2
      have : 3 ≤ q := by omega
      have : m * 3 ≤ m * q := Nat.mul_le_mul_left m this
      omega
    omega
  have z58 : k = 2 * m := by
    rw [hq, z114]
    ring
  -- Step 10: Sum d h over h ∈ H and derive contradiction
  let B₁ := B ∩ H
  let B₂ := B ∩ Hᶜ
  set a := B₁.card
  set b := B₂.card
  have z3 : Hᶜ.card = m := by
    have := Finset.card_compl_add_card H
    simp only [Fintype.card_fin] at this
    omega
  have z97 : a + b = B.card := by
    have z4 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have z2 : B₁ ∪ B₂ = B := by
      ext u
      simp only [B₁, B₂, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      by_cases hu : u ∈ H <;> simp [hu]
    rw [← Finset.card_union_of_disjoint z4, z2]
  have z123 : a ≤ m := Finset.card_le_card Finset.inter_subset_right
  have z125 : b ≤ m := by
    calc
      b ≤ Hᶜ.card := Finset.card_le_card Finset.inter_subset_right
      _ = m := z3
  have z45 : ∑ h ∈ H, d h = 2 * (a * (m - a) + b * (m - b)) := by
    have h1 : ∑ h ∈ H, d h = 2 * ∑ u ∈ B, (H.image (fun h => u - h) \ B).card := by
      calc
        ∑ h ∈ H, d h = ∑ h ∈ H, 2 * (B \ B.image (· + h)).card := by
          simp_rw [z10]
        _ = 2 * ∑ h ∈ H, (B \ B.image (· + h)).card := by rw [← Finset.mul_sum]
        _ = 2 * ∑ u ∈ B, (H.image (fun h => u - h) \ B).card := by rw [q5]
    rw [h1]
    congr 1
    have z4 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have z2 : B₁ ∪ B₂ = B := by
      ext u
      simp only [B₁, B₂, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      by_cases hu : u ∈ H <;> simp [hu]
    have z63 : ∑ u ∈ B₁, (H.image (fun h => u - h) \ B).card = a * (m - a) := by
      calc
        ∑ u ∈ B₁, (H.image (fun h => u - h) \ B).card = ∑ _u ∈ B₁, (m - a) := by
          apply Finset.sum_congr rfl
          intro u hu
          have z71 : u ∈ H := (Finset.mem_inter.mp hu).2
          have z14 : H.image (fun h => u - h) = H := by
            ext w
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨h, hh, rfl⟩
              exact z1 u z71 h hh
            · intro hw
              exact ⟨u - w, z1 u z71 w hw, sub_sub_cancel u w⟩
          rw [z14]
          have z44 : (H \ B).card + (H ∩ B).card = H.card := Finset.card_sdiff_add_card_inter H B
          rw [Finset.inter_comm] at z44
          have z122 : (B ∩ H).card = a := rfl
          have z127 : H.card = m := rfl
          omega
        _ = a * (m - a) := by simp [a]
    have z64 : ∑ u ∈ B₂, (H.image (fun h => u - h) \ B).card = b * (m - b) := by
      calc
        ∑ u ∈ B₂, (H.image (fun h => u - h) \ B).card = ∑ _u ∈ B₂, (m - b) := by
          apply Finset.sum_congr rfl
          intro u hu
          have z93 : u ∈ Hᶜ := (Finset.mem_inter.mp hu).2
          have z48 : u ∉ H := Finset.mem_compl.mp z93
          have z14 : H.image (fun h => u - h) = Hᶜ := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw
              obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
              refine Finset.mem_compl.mpr fun z0 => z48 ?_
              have := z11 (u - h) z0 h hh
              simpa [sub_add_cancel] using this
            · rw [z3,
                Finset.card_image_of_injective H (fun x y h => by simpa using congrArg (u - ·) h)]
          rw [z14]
          have z44 : (Hᶜ \ B).card + (Hᶜ ∩ B).card = Hᶜ.card :=
            Finset.card_sdiff_add_card_inter Hᶜ B
          rw [Finset.inter_comm] at z44
          have z124 : (B ∩ Hᶜ).card = b := rfl
          omega
        _ = b * (m - b) := by simp [b]
    calc
      ∑ u ∈ B, (H.image (fun h => u - h) \ B).card
          = ∑ u ∈ B₁ ∪ B₂, (H.image (fun h => u - h) \ B).card := by rw [z2]
      _ = ∑ u ∈ B₁, (H.image (fun h => u - h) \ B).card +
          ∑ u ∈ B₂, (H.image (fun h => u - h) \ B).card := Finset.sum_union z4
      _ = a * (m - a) + b * (m - b) := by rw [z63, z64]
  have z46 : 25 * (a * (m - a) + b * (m - b)) ≤ m ^ 2 := by
    have z5 : 25 * ∑ h ∈ H, d h ≤ 2 * m ^ 2 := by
      calc
        25 * ∑ h ∈ H, d h = ∑ h ∈ H, 25 * d h := by rw [Finset.mul_sum]
        _ ≤ ∑ _h ∈ H, k := Finset.sum_le_sum fun h hh => z29 h hh
        _ = m * k := by simp [m]
        _ = 2 * m ^ 2 := by rw [z58]; ring
    rw [z45] at z5
    omega
  -- Overlap bounds on B₁ and B₂
  set c := (B ∩ B.image (- ·)).card
  have z84 : 50 * c ≤ m := by omega
  have z82 : 2 * a ≤ m + c := by
    have z0 : B₁ ∩ B₁.image (- ·) ⊆ B ∩ B.image (- ·) := by
      apply Finset.inter_subset_inter Finset.inter_subset_left
      exact Finset.image_subset_image Finset.inter_subset_left
    have z17 : (B₁ ∩ B₁.image (- ·)).card ≤ c := Finset.card_le_card z0
    have z8 : B₁ ∪ B₁.image (- ·) ⊆ H := by
      refine Finset.union_subset Finset.inter_subset_right ?_
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact z12 v (Finset.mem_inter.mp hv).2
    have z5 : (B₁ ∪ B₁.image (- ·)).card ≤ m := Finset.card_le_card z8
    have z30 : (B₁.image (- ·)).card = a :=
      Finset.card_image_of_injective B₁ neg_injective
    have z26 := Finset.card_union_add_card_inter B₁ (B₁.image (- ·))
    omega
  have z83 : 2 * b ≤ m + c := by
    have z0 : B₂ ∩ B₂.image (- ·) ⊆ B ∩ B.image (- ·) := by
      apply Finset.inter_subset_inter Finset.inter_subset_left
      exact Finset.image_subset_image Finset.inter_subset_left
    have z17 : (B₂ ∩ B₂.image (- ·)).card ≤ c := Finset.card_le_card z0
    have z8 : B₂ ∪ B₂.image (- ·) ⊆ Hᶜ := by
      refine Finset.union_subset Finset.inter_subset_right ?_
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have z49 : v ∉ H := Finset.mem_compl.mp (Finset.mem_inter.mp hv).2
      exact Finset.mem_compl.mpr fun z113 => z49 (by simpa using z12 (-v) z113)
    have z5 : (B₂ ∪ B₂.image (- ·)).card ≤ m := by
      calc
        (B₂ ∪ B₂.image (- ·)).card ≤ Hᶜ.card := Finset.card_le_card z8
        _ = m := z3
    have z30 : (B₂.image (- ·)).card = b :=
      Finset.card_image_of_injective B₂ neg_injective
    have z26 := Finset.card_union_add_card_inter B₂ (B₂.image (- ·))
    omega
  have z55 : 49 * m ≤ 100 * a := by omega
  have z42 : 49 * m ≤ 100 * (m - a) := by omega
  have z90 : 2401 * m ^ 2 ≤ 10000 * (a * (m - a)) := by
    have z15 := Nat.mul_le_mul z55 z42
    calc
      2401 * m ^ 2 = (49 * m) * (49 * m) := by ring
      _ ≤ (100 * a) * (100 * (m - a)) := z15
      _ = 10000 * (a * (m - a)) := by ring
  have z89 : 10000 * (a * (m - a)) ≤ 400 * m ^ 2 := by
    have : 25 * (a * (m - a)) ≤ m ^ 2 := by omega
    omega
  have z138 : 0 < m ^ 2 := Nat.pow_pos z41
  omega


theorem OMA.solution : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1_H2_R1.H1 := by
  exact q7
