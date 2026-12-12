import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R2

/-!
# The analytic half of the `AME(10, 10)` reduction: a distance-six code gives `AME(10, 10)`

This file proves `H2` of reduction `OpenQuantumProblem35.ame_10_10_open.R2`: for every set `C` of
`10^5` words in `[10]^10` whose members differ pairwise in at least six coordinates, the uniform
superposition over `C` has maximally mixed five-party marginals in every party order.

The argument is a counting argument, not a numerical check of the `252` five-party marginals.  For
a fixed order of the parties, split every word into its first five and last five coordinates in
that order.  Two distinct codewords cannot agree on five coordinates (distance `≥ 6`), so the
first half determines the codeword; since there are exactly `10^5` codewords and `10^5` five-party
configurations, every first half occurs exactly once.  That is exactly the hypothesis of
`reducedDensityFirst_of_completion`, which identifies the five-party marginal as
`(coeff * star coeff) • 1 = (1/10^5) • 1`, the maximally mixed state.

Credit: @MBimrose
-/

namespace OMA.AME1010.R2H2

open OpenQuantumProblem35
open OMA.R_OpenQuantumProblem35_ame_10_10_open_R2 (norm_sqrt_amp_sq sqrt_amp_mul_star)
open scoped BigOperators

/- ## Reading a permuted split -/

/-- Given a permutation `π` of the parties, `m ≤ n` and a pair `(x, z)`, the configuration `h`
with `h (π i) = x i` for `i < m` and `h (π i) = z (i - m)` otherwise.  Equivalently,
`h ∘ π` is the concatenation of `x` and `z`. -/
noncomputable def combinePerm {n d : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ)
    (x : Config m d) (z : Config (n - m) d) : Config n d :=
  fun i =>
    if h : (π i).1 < m then x ⟨(π i).1, h⟩
    else
      z ⟨(π i).1 - m, by
        have := Nat.le_of_not_gt h
        omega⟩

/-- Composing the ordinary split with a permutation gives the permuted split. -/
lemma combineFirst_comp_perm {n d m : ℕ} (hm : m ≤ n) (π : Equiv.Perm (Fin n))
    (x : Config m d) (z : Config (n - m) d) :
    (fun i => combineFirst (n := n) (d := d) m hm x z (π i)) = combinePerm π m x z := by
  funext i
  simp only [combineFirst, combinePerm]

/-- The permuted split is injective. -/
lemma combinePerm_injective {n d m : ℕ} (hm : m ≤ n) (π : Equiv.Perm (Fin n)) :
    Function.Injective (fun p : Config m d × Config (n - m) d =>
      combinePerm π m p.1 p.2) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ h
  have hx : x = x' := by
    funext k
    have := congrFun h (π.symm (leftIndex hm k))
    simpa [combinePerm, leftIndex] using this
  have hz : z = z' := by
    funext j
    have := congrFun h (π.symm (rightIndex hm j))
    simpa [combinePerm, rightIndex] using this
  rw [hx, hz]

/- ## The five parties recorded on each side of a permuted split -/

/-- For a ten-party configuration, the values on the five parties `π.symm '' {0,…,4}`,
reindexed as a five-party configuration. -/
noncomputable def part (π : Equiv.Perm (Fin 10)) (c : Config 10 10) : Config 5 10 :=
  fun k => c (π.symm (leftIndex (by decide : 5 ≤ 10) k))

/-- For a ten-party configuration, the values on the five parties `π.symm '' {5,…,9}`,
reindexed as a five-party configuration. -/
noncomputable def rest (π : Equiv.Perm (Fin 10)) (c : Config 10 10) : Config 5 10 :=
  fun j => c (π.symm (rightIndex (by decide : 5 ≤ 10) j))

/-- The `part` of a permuted split is the first half. -/
lemma part_combinePerm (π : Equiv.Perm (Fin 10)) (x z : Config 5 10) :
    part π (combinePerm π 5 x z) = x := by
  funext k
  simp [part, combinePerm, leftIndex]

/-- The `rest` of a permuted split is the second half. -/
lemma rest_combinePerm (π : Equiv.Perm (Fin 10)) (x z : Config 5 10) :
    rest π (combinePerm π 5 x z) = z := by
  funext j
  have hval : (π (π.symm (rightIndex (by decide : 5 ≤ 10) j))).1 = 5 + j.1 := by
    have e : π (π.symm (rightIndex (by decide : 5 ≤ 10) j)) =
        rightIndex (by decide : 5 ≤ 10) j := Equiv.apply_symm_apply π _
    rw [e]
    rfl
  have hnot : ¬ (π (π.symm (rightIndex (by decide : 5 ≤ 10) j))).1 < 5 := by
    rw [hval]
    omega
  have hfin : (⟨(π (π.symm (rightIndex (by decide : 5 ≤ 10) j))).1 - 5, by
      rw [hval]
      omega⟩ : Fin 5) = j := by
    apply Fin.ext
    simp only
    rw [hval]
    omega
  simp only [rest]
  rw [combinePerm, dif_neg hnot, hfin]

/-- Pointwise form of `rest_combinePerm`. -/
lemma rest_combinePerm_apply (π : Equiv.Perm (Fin 10)) (x z : Config 5 10) (k : Fin 5) :
    combinePerm π 5 x z (π.symm (rightIndex (by decide : 5 ≤ 10) k)) = z k := by
  have := congrFun (rest_combinePerm π x z) k
  simpa [rest] using this

/-- Pointwise form of `part_combinePerm`. -/
lemma part_combinePerm_apply (π : Equiv.Perm (Fin 10)) (x z : Config 5 10) (k : Fin 5) :
    combinePerm π 5 x z (π.symm (leftIndex (by decide : 5 ≤ 10) k)) = x k := by
  have := congrFun (part_combinePerm π x z) k
  simpa [part] using this

/-- A word is recovered from its `part` and `rest`. -/
lemma combinePerm_eta (π : Equiv.Perm (Fin 10)) (c : Config 10 10) :
    combinePerm π 5 (part π c) (rest π c) = c := by
  funext i
  rw [combinePerm]
  by_cases h : (π i).1 < 5
  · rw [dif_pos h]
    have h1 : leftIndex (by decide : 5 ≤ 10) ⟨(π i).1, h⟩ = π i := Fin.ext rfl
    simp only [part, h1, Equiv.symm_apply_apply]
  · rw [dif_neg h]
    have hle : 5 ≤ (π i).1 := Nat.le_of_not_lt h
    have h1 : rightIndex (by decide : 5 ≤ 10) ⟨(π i).1 - 5, by omega⟩ = π i := by
      apply Fin.ext
      simp only [rightIndex]
      omega
    simp only [rest, h1, Equiv.symm_apply_apply]

/-- Two codewords that agree on five parties are equal: a length-ten code of minimum distance
six is determined by any five of its coordinates. -/
lemma eq_of_agree_five {C : Finset (Config 10 10)}
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    {c c' : Config 10 10} (hc : c ∈ C) (hc' : c' ∈ C)
    {S : Finset (Fin 10)} (hS : S.card = 5) (h : ∀ i ∈ S, c i = c' i) : c = c' := by
  by_contra hne
  have h5 := hdist c hc c' hc' hne
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin 10 => c i = c' i) := by
    intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h i hi⟩
  have hge : 5 ≤ (Finset.univ.filter (fun i : Fin 10 => c i = c' i)).card := by
    simpa [hS] using Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 10))) (p := fun i : Fin 10 => c i = c' i)
  have huniv : (Finset.univ : Finset (Fin 10)).card = 10 := by simp
  have hle : (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card ≤ 5 := by
    have hsame : (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card =
        (Finset.univ.filter (fun i : Fin 10 => ¬ (c i = c' i))).card := rfl
    omega
  omega

/-- The five-party `part` map is injective on the code. -/
lemma part_injective {C : Finset (Config 10 10)}
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) {c c' : Config 10 10}
    (hc : c ∈ C) (hc' : c' ∈ C) (heq : part π c = part π c') : c = c' := by
  refine eq_of_agree_five hdist hc hc'
    (S := Finset.univ.image (fun k : Fin 5 => π.symm (leftIndex (by decide : 5 ≤ 10) k))) ?_ ?_
  · rw [Finset.card_image_of_injective]
    · simp
    · intro k k' hkk
      have h1 : leftIndex (by decide : 5 ≤ 10) k = leftIndex (by decide : 5 ≤ 10) k' := by
        have := congrArg π hkk
        simpa using this
      exact Fin.ext (by simpa [leftIndex] using congrArg Fin.val h1)
  · intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    exact congrFun heq k

/-- Every five-party configuration occurs in the code. -/
lemma exists_completion {C : Finset (Config 10 10)} (hcard : C.card = 10 ^ 5)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) (x : Config 5 10) :
    ∃ z : Config 5 10, combinePerm π 5 x z ∈ C := by
  classical
  set φ : ↥C → Config 5 10 := fun c => part π c.1 with hφ
  have hφinj : Function.Injective φ := by
    intro a b hab
    exact Subtype.ext (part_injective hdist π a.2 b.2 hab)
  have hcardC : Fintype.card ↥C = 10 ^ 5 := by
    rw [Fintype.card_coe, hcard]
  have hcard5 : Fintype.card (Config 5 10) = 10 ^ 5 := by simp
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφinj, by rw [hcardC, hcard5]⟩
  obtain ⟨c, hc⟩ := hbij.2 x
  refine ⟨rest π c.1, ?_⟩
  have : combinePerm π 5 (part π c.1) (rest π c.1) = c.1 := combinePerm_eta π c.1
  rw [← hc]
  rw [this]
  exact c.2

/-- A completion of the five-party configurations of the code. -/
noncomputable def completion {C : Finset (Config 10 10)} (hcard : C.card = 10 ^ 5)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) (x : Config 5 10) : Config 5 10 :=
  Classical.choose (exists_completion hcard hdist π x)

/-- The chosen completion really is a codeword. -/
lemma completion_spec {C : Finset (Config 10 10)} (hcard : C.card = 10 ^ 5)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) (x : Config 5 10) :
    combinePerm π 5 x (completion hcard hdist π x) ∈ C :=
  Classical.choose_spec (exists_completion hcard hdist π x)

/-- The only codeword with first half `x` has second half `completion x`. -/
lemma mem_iff_completion {C : Finset (Config 10 10)} (hcard : C.card = 10 ^ 5)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) (x z : Config 5 10) :
    combinePerm π 5 x z ∈ C ↔ z = completion hcard hdist π x := by
  constructor
  · intro hmem
    have h1 : part π (combinePerm π 5 x z) =
        part π (combinePerm π 5 x (completion hcard hdist π x)) := by
      rw [part_combinePerm, part_combinePerm]
    have h2 : combinePerm π 5 x z = combinePerm π 5 x (completion hcard hdist π x) :=
      part_injective hdist π hmem (completion_spec hcard hdist π x) h1
    have hpair : ((x, z) : Config 5 10 × Config 5 10) =
        (x, completion hcard hdist π x) :=
      combinePerm_injective (n := 10) (d := 10) (m := 5) (by decide) π h2
    exact congrArg Prod.snd hpair
  · intro hz
    rw [hz]
    exact completion_spec hcard hdist π x

/-- Completions of different five-party configurations differ. -/
lemma completion_injective {C : Finset (Config 10 10)} (hcard : C.card = 10 ^ 5)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) :
    Function.Injective (completion hcard hdist π) := by
  intro x x' hxx
  have h1 : combinePerm π 5 x (completion hcard hdist π x) ∈ C :=
    completion_spec hcard hdist π x
  have h2 : combinePerm π 5 x' (completion hcard hdist π x') ∈ C :=
    completion_spec hcard hdist π x'
  have h3 : combinePerm π 5 x (completion hcard hdist π x) =
      combinePerm π 5 x' (completion hcard hdist π x') := by
    refine eq_of_agree_five hdist h1 h2
      (S := Finset.univ.image (fun j : Fin 5 => π.symm (rightIndex (by decide : 5 ≤ 10) j))) ?_ ?_
    · rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h4 : rightIndex (by decide : 5 ≤ 10) a = rightIndex (by decide : 5 ≤ 10) b := by
          have := congrArg π hab
          simpa using this
        exact Fin.ext (by simpa [rightIndex] using congrArg Fin.val h4)
    · intro i hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      rw [rest_combinePerm_apply, rest_combinePerm_apply, hxx]
  have h4 : x = x' := by
    have := congrArg (part π) h3
    rwa [part_combinePerm, part_combinePerm] at this
  exact h4

/- ## The uniform superposition over a code -/

/-- The amplitude `1/sqrt(10^5)` of the uniform superposition over the code (the same term as in
the reduction, where it is written inline). -/
noncomputable def codeCoeff : ℂ := ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ)

lemma norm_codeCoeff_sq : ‖codeCoeff‖ ^ 2 = ((10 ^ 5 : ℝ))⁻¹ := by
  simp [codeCoeff]

lemma norm_codeCoeff_mul_star :
    codeCoeff * star codeCoeff = ((10 ^ 5 : ℂ))⁻¹ := by
  simpa [codeCoeff] using sqrt_amp_mul_star

/-- The uniform superposition over a subset `C` of the computational basis. -/
noncomputable def codeState (C : Finset (Config 10 10)) : StateVector 10 10 :=
  mkStateVector fun x => if x ∈ C then codeCoeff else 0

@[simp]
lemma codeState_apply (C : Finset (Config 10 10)) (x : Config 10 10) :
    codeState C x = if x ∈ C then codeCoeff else 0 := rfl

/-- The uniform superposition over a code of `10^5` words is normalized. -/
lemma codeState_isNormalized (C : Finset (Config 10 10)) (hcard : C.card = 10 ^ 5) :
    IsNormalized (codeState C) := by
  rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ x : Config 10 10, ‖codeState C x‖ ^ 2 = C.card * ((10 ^ 5 : ℝ))⁻¹ := by
    have hcongr : ∀ x : Config 10 10, ‖codeState C x‖ ^ 2 =
        (if x ∈ C then ((10 ^ 5 : ℝ))⁻¹ else 0) := by
      intro x
      by_cases hx : x ∈ C
      · simp [codeState_apply, hx, norm_codeCoeff_sq]
      · simp [codeState_apply, hx]
    rw [Finset.sum_congr rfl fun x _ => hcongr x]
    rw [← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcard]
  norm_num

/- ## The sufficiency step -/

/-- The five-party marginals of the permuted uniform superposition are maximally mixed. -/
lemma hasMaximallyMixed_perm {C : Finset (Config 10 10)} (hcard : C.card = 10 ^ 5)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) :
    HasMaximallyMixedFirstReduction (n := 10) (d := 10) (10 / 2) (Nat.div_le_self 10 2)
      (permuteState π (codeState C)) := by
  refine hasMaximallyMixedFirstReduction_of_completion (n := 10) (d := 10) (m := 10 / 2)
    (hm := Nat.div_le_self 10 2) (ψ := permuteState π (codeState C))
    (completion := completion hcard hdist π) (coeff := codeCoeff) ?_ ?_ ?_
  · -- the amplitudes of the permuted state are those of the permuted split
    intro x z
    rw [permuteState_apply]
    have hperm : permuteConfig π (combineFirst (n := 10) (d := 10) (10 / 2)
        (Nat.div_le_self 10 2) x z) = combinePerm π 5 x z := by
      funext i
      simp only [permuteConfig, combineFirst, combinePerm]
    rw [hperm, codeState_apply]
    by_cases hz : z = completion hcard hdist π x
    · rw [if_pos ((mem_iff_completion hcard hdist π x z).2 hz), if_pos hz]
    · rw [if_neg (fun hmem => hz ((mem_iff_completion hcard hdist π x z).1 hmem)),
        if_neg hz]
  · exact completion_injective hcard hdist π
  · rw [norm_codeCoeff_mul_star, card_config]
    norm_num


end OMA.AME1010.R2H2

/-- `H2` of the reduction: a code of `10^5` words of `[10]^10` at distance `6` gives maximally
mixed five-party marginals in every party order. -/
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.H2 := by
  intro C hcard hdist π
  exact OMA.AME1010.R2H2.hasMaximallyMixed_perm hcard hdist π
