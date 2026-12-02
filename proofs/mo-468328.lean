import OMAStatements.S_mo_468328

namespace OMA.S_mo_468328_proof

open OMA.S_mo_468328
open scoped InnerProductSpace

section CAR

variable {N : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {A : Fin N → (V →L[ℂ] V)}

/-- The joint vacuum subspace `⨅ i, ker (A i)`. -/
noncomputable def vacSubspace (A : Fin N → (V →L[ℂ] V)) : Submodule ℂ V :=
  ⨅ i : Fin N, LinearMap.ker (A i).toLinearMap

/-- Number projection `P i = A_i† A_i`. -/
noncomputable def projP (A : Fin N → (V →L[ℂ] V)) (i : Fin N) : V →L[ℂ] V :=
  (A i).adjoint * A i

/-- Complementary vacuum projection `Q i = A_i A_i†`. -/
noncomputable def projQ (A : Fin N → (V →L[ℂ] V)) (i : Fin N) : V →L[ℂ] V :=
  A i * (A i).adjoint

/-- Mode projection `P i` if `i ∈ S` and `Q i` if `i ∉ S`. -/
noncomputable def projE (A : Fin N → (V →L[ℂ] V)) (S : Finset (Fin N)) (i : Fin N) : V →L[ℂ] V :=
  if i ∈ S then projP A i else projQ A i

/-- Ordered product of creation operators along a list of indices. -/
noncomputable def creationList (A : Fin N → (V →L[ℂ] V)) (l : List (Fin N)) : V →L[ℂ] V :=
  (l.map fun i => (A i).adjoint).prod

/-- Ordered product of annihilation operators in reverse order along a list of indices. -/
noncomputable def annihilList (A : Fin N → (V →L[ℂ] V)) (l : List (Fin N)) : V →L[ℂ] V :=
  (l.reverse.map A).prod

/-- Ordered product of annihilation operators for a finset `S`. -/
noncomputable def annihilProd (A : Fin N → (V →L[ℂ] V)) (S : Finset (Fin N)) : V →L[ℂ] V :=
  annihilList A (S.sort (· ≤ ·))

/-- Spectral projection product along an explicit list of modes. -/
noncomputable def specProjList (A : Fin N → (V →L[ℂ] V))
    (l : List (Fin N)) (S : Finset (Fin N)) : V →L[ℂ] V :=
  (l.map (projE A S)).prod

/-- Full spectral projection onto the occupation sector `S`. -/
noncomputable def specProj (A : Fin N → (V →L[ℂ] V)) (S : Finset (Fin N)) : V →L[ℂ] V :=
  specProjList A (List.finRange N) S

/- Basic CAR identities -/

lemma mem_vacSubspace_iff (v : V) : v ∈ vacSubspace A ↔ ∀ i : Fin N, A i v = 0 := by
  simp only [vacSubspace, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

lemma mul_A_comm (hAA : ∀ i j, A i * A j + A j * A i = 0) (i j : Fin N) :
    A i * A j = -(A j * A i) :=
  add_eq_zero_iff_eq_neg.mp (hAA i j)

lemma mul_adjoint_comm
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (i j : Fin N) :
    (A i).adjoint * (A j).adjoint = -((A j).adjoint * (A i).adjoint) :=
  add_eq_zero_iff_eq_neg.mp (hAdAd i j)

lemma mul_A_adjoint_of_ne
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    A i * (A j).adjoint = -((A j).adjoint * A i) := by
  have h := hAAd i j
  rw [if_neg hij] at h
  exact add_eq_zero_iff_eq_neg.mp h

lemma mul_adjoint_A_of_ne
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    (A i).adjoint * A j = -(A j * (A i).adjoint) := by
  have h := hAAd j i
  rw [if_neg hij.symm] at h
  exact add_eq_zero_iff_eq_neg'.mp h

lemma mul_A_self (hAA : ∀ i j, A i * A j + A j * A i = 0) (i : Fin N) :
    A i * A i = 0 := by
  have h2 : (2 : ℂ) • (A i * A i) = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact hAA i i
  have hinv : (2 : ℂ)⁻¹ • ((2 : ℂ) • (A i * A i)) = (2 : ℂ)⁻¹ • (0 : V →L[ℂ] V) :=
    congrArg ((2 : ℂ)⁻¹ • ·) h2
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hinv
  exact hinv

lemma projQ_add_projP
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (i : Fin N) :
    projQ A i + projP A i = 1 := by
  have h := hAAd i i
  rw [if_pos rfl] at h
  exact h

lemma projP_add_projQ
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (i : Fin N) :
    projP A i + projQ A i = 1 := by
  rw [add_comm]
  exact projQ_add_projP hAAd i

lemma projQ_eq_one_sub_projP
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (i : Fin N) :
    projQ A i = 1 - projP A i := by
  rw [← projQ_add_projP hAAd i, add_sub_cancel_right]

lemma projP_eq_one_sub_projQ
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (i : Fin N) :
    projP A i = 1 - projQ A i := by
  rw [← projP_add_projQ hAAd i, add_sub_cancel_right]

lemma projP_mul_projQ (hAA : ∀ i j, A i * A j + A j * A i = 0) (i : Fin N) :
    projP A i * projQ A i = 0 := by
  dsimp only [projP, projQ]
  rw [mul_assoc, ← mul_assoc (A i) (A i), mul_A_self hAA i, zero_mul, mul_zero]

lemma projP_mul_projP
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (i : Fin N) :
    projP A i * projP A i = projP A i := by
  calc projP A i * projP A i
      = projP A i * (1 - projQ A i) := by rw [projP_eq_one_sub_projQ hAAd i]
    _ = projP A i - projP A i * projQ A i := by rw [mul_sub, mul_one]
    _ = projP A i := by rw [projP_mul_projQ hAA i, sub_zero]

lemma A_mul_projQ (hAA : ∀ i j, A i * A j + A j * A i = 0) (i : Fin N) :
    A i * projQ A i = 0 := by
  dsimp only [projQ]
  rw [← mul_assoc, mul_A_self hAA i, zero_mul]

lemma A_mul_projP_of_ne
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    A i * projP A j = projP A j * A i := by
  dsimp only [projP]
  calc A i * ((A j).adjoint * A j)
      = (A i * (A j).adjoint) * A j := by rw [← mul_assoc]
    _ = (-((A j).adjoint * A i)) * A j := by rw [mul_A_adjoint_of_ne hAAd hij]
    _ = -((A j).adjoint * (A i * A j)) := by rw [neg_mul, mul_assoc]
    _ = -((A j).adjoint * (-(A j * A i))) := by rw [mul_A_comm hAA i j]
    _ = ((A j).adjoint * A j) * A i := by rw [mul_neg, neg_neg, ← mul_assoc]

lemma A_mul_projQ_of_ne
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    A i * projQ A j = projQ A j * A i := by
  calc A i * projQ A j
      = A i * (1 - projP A j) := by rw [projQ_eq_one_sub_projP hAAd j]
    _ = A i - A i * projP A j := by rw [mul_sub, mul_one]
    _ = A i - projP A j * A i := by rw [A_mul_projP_of_ne hAA hAAd hij]
    _ = (1 - projP A j) * A i := by rw [sub_mul, one_mul]
    _ = projQ A j * A i := by rw [← projQ_eq_one_sub_projP hAAd j]

lemma adjoint_mul_projP_of_ne
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    (A i).adjoint * projP A j = projP A j * (A i).adjoint := by
  dsimp only [projP]
  calc (A i).adjoint * ((A j).adjoint * A j)
      = ((A i).adjoint * (A j).adjoint) * A j := by rw [← mul_assoc]
    _ = (-((A j).adjoint * (A i).adjoint)) * A j := by rw [mul_adjoint_comm hAdAd i j]
    _ = -((A j).adjoint * ((A i).adjoint * A j)) := by rw [neg_mul, mul_assoc]
    _ = -((A j).adjoint * (-(A j * (A i).adjoint))) := by rw [mul_adjoint_A_of_ne hAAd hij]
    _ = ((A j).adjoint * A j) * (A i).adjoint := by rw [mul_neg, neg_neg, ← mul_assoc]

lemma adjoint_mul_projQ_of_ne
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    (A i).adjoint * projQ A j = projQ A j * (A i).adjoint := by
  calc (A i).adjoint * projQ A j
      = (A i).adjoint * (1 - projP A j) := by rw [projQ_eq_one_sub_projP hAAd j]
    _ = (A i).adjoint - (A i).adjoint * projP A j := by rw [mul_sub, mul_one]
    _ = (A i).adjoint - projP A j * (A i).adjoint := by rw [adjoint_mul_projP_of_ne hAdAd hAAd hij]
    _ = (1 - projP A j) * (A i).adjoint := by rw [sub_mul, one_mul]
    _ = projQ A j * (A i).adjoint := by rw [← projQ_eq_one_sub_projP hAAd j]

lemma A_mul_projE_of_ne
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (S : Finset (Fin N)) {i j : Fin N} (hij : i ≠ j) :
    A i * projE A S j = projE A S j * A i := by
  dsimp only [projE]
  split_ifs
  · exact A_mul_projP_of_ne hAA hAAd hij
  · exact A_mul_projQ_of_ne hAA hAAd hij

lemma adjoint_mul_projE_of_ne
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (S : Finset (Fin N)) {i j : Fin N} (hij : i ≠ j) :
    (A i).adjoint * projE A S j = projE A S j * (A i).adjoint := by
  dsimp only [projE]
  split_ifs
  · exact adjoint_mul_projP_of_ne hAdAd hAAd hij
  · exact adjoint_mul_projQ_of_ne hAdAd hAAd hij

lemma projP_mul_projE_of_ne
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (S : Finset (Fin N)) {i j : Fin N} (hij : i ≠ j) :
    projP A i * projE A S j = projE A S j * projP A i := by
  calc projP A i * projE A S j
      = (A i).adjoint * (A i * projE A S j) := by rw [projP, mul_assoc]
    _ = (A i).adjoint * (projE A S j * A i) := by rw [A_mul_projE_of_ne hAA hAAd S hij]
    _ = ((A i).adjoint * projE A S j) * A i := by rw [← mul_assoc]
    _ = (projE A S j * (A i).adjoint) * A i := by rw [adjoint_mul_projE_of_ne hAdAd hAAd S hij]
    _ = projE A S j * projP A i := by rw [mul_assoc]; rfl

/- Creation and annihilation list products -/

lemma creationList_nil : creationList A [] = 1 := rfl

lemma creationList_cons (i : Fin N) (l : List (Fin N)) :
    creationList A (i :: l) = (A i).adjoint * creationList A l := by
  simp only [creationList, List.map_cons, List.prod_cons]

lemma annihilList_nil : annihilList A [] = 1 := rfl

lemma annihilList_cons (i : Fin N) (l : List (Fin N)) :
    annihilList A (i :: l) = annihilList A l * A i := by
  simp only [annihilList, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]

lemma A_mul_creationList_of_notMem
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {j : Fin N} {l : List (Fin N)} (hj : j ∉ l) :
    A j * creationList A l = ((-1 : ℂ) ^ l.length) • (creationList A l * A j) := by
  induction l with
  | nil =>
    simp [creationList_nil]
  | cons i t ih =>
    have hji : j ≠ i := fun h => hj (by simp [h])
    have hjt : j ∉ t := fun h => hj (by simp [h])
    calc A j * creationList A (i :: t)
        = (A j * (A i).adjoint) * creationList A t := by rw [creationList_cons, ← mul_assoc]
      _ = (-((A i).adjoint * A j)) * creationList A t := by rw [mul_A_adjoint_of_ne hAAd hji]
      _ = -((A i).adjoint * (A j * creationList A t)) := by rw [neg_mul, mul_assoc]
      _ = -((A i).adjoint * (((-1 : ℂ) ^ t.length) • (creationList A t * A j))) := by
          rw [ih hjt]
      _ = -(((-1 : ℂ) ^ t.length) • ((A i).adjoint * (creationList A t * A j))) := by
          rw [mul_smul_comm]
      _ = (-((-1 : ℂ) ^ t.length)) • ((A i).adjoint * (creationList A t * A j)) := by
          rw [← neg_smul]
      _ = ((-1 : ℂ) ^ (i :: t).length) • (creationList A (i :: t) * A j) := by
          rw [List.length_cons, pow_succ', neg_one_mul, ← mul_assoc, creationList_cons]

lemma A_creationList_apply_of_notMem
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {j : Fin N} {l : List (Fin N)} (hj : j ∉ l) {w : V} (hw : w ∈ vacSubspace A) :
    A j (creationList A l w) = 0 := by
  have h1 : A j (creationList A l w) = (A j * creationList A l) w := rfl
  rw [h1, A_mul_creationList_of_notMem hAAd hj, smul_apply, mul_apply_eq_comp,
    (mem_vacSubspace_iff w).mp hw j, map_zero, smul_zero]

lemma creationList_pull_front
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    {j : Fin N} {l : List (Fin N)} (hj : j ∈ l) :
    ∃ (c : ℂ) (l' : List (Fin N)),
      creationList A l = c • ((A j).adjoint * creationList A l') := by
  induction l with
  | nil =>
    cases hj
  | cons i t ih =>
    rcases List.mem_cons.mp hj with rfl | hjt
    · refine ⟨1, t, ?_⟩
      rw [one_smul, creationList_cons]
    · obtain ⟨c, t', ht'⟩ := ih hjt
      refine ⟨-c, i :: t', ?_⟩
      calc creationList A (i :: t)
          = (A i).adjoint * creationList A t := creationList_cons i t
        _ = (A i).adjoint * (c • ((A j).adjoint * creationList A t')) := by rw [ht']
        _ = c • ((A i).adjoint * ((A j).adjoint * creationList A t')) := by rw [mul_smul_comm]
        _ = c • (((A i).adjoint * (A j).adjoint) * creationList A t') := by rw [← mul_assoc]
        _ = c • ((-((A j).adjoint * (A i).adjoint)) * creationList A t') := by
            rw [mul_adjoint_comm hAdAd i j]
        _ = c • (-((A j).adjoint * ((A i).adjoint * creationList A t'))) := by
            rw [neg_mul, mul_assoc]
        _ = (-c) • ((A j).adjoint * creationList A (i :: t')) := by
            rw [smul_neg, ← neg_smul, creationList_cons]

lemma inner_creationList_eq_zero_of_mem_notMem
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {l l' : List (Fin N)} {j : Fin N} (hjl : j ∈ l) (hjl' : j ∉ l')
    {u w : V} (hw : w ∈ vacSubspace A) :
    ⟪creationList A l u, creationList A l' w⟫_ℂ = 0 := by
  obtain ⟨c, t, ht⟩ := creationList_pull_front hAdAd hjl
  rw [ht, smul_apply, inner_smul_left, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_left, A_creationList_apply_of_notMem hAAd hjl' hw,
    inner_zero_right, mul_zero]

lemma inner_creationProd_eq_zero_of_ne
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {S T : Finset (Fin N)} (hST : S ≠ T)
    {u w : V} (hu : u ∈ vacSubspace A) (hw : w ∈ vacSubspace A) :
    ⟪creationProd A S u, creationProd A T w⟫_ℂ = 0 := by
  have hdiff : (∃ j, j ∈ S ∧ j ∉ T) ∨ (∃ j, j ∈ T ∧ j ∉ S) := by
    by_contra h
    apply hST
    ext j
    constructor
    · intro hjS
      by_contra hjT
      exact h (Or.inl ⟨j, hjS, hjT⟩)
    · intro hjT
      by_contra hjS
      exact h (Or.inr ⟨j, hjT, hjS⟩)
  rcases hdiff with ⟨j, hjS, hjT⟩ | ⟨j, hjT, hjS⟩
  · exact inner_creationList_eq_zero_of_mem_notMem hAdAd hAAd
      ((Finset.mem_sort (· ≤ ·)).mpr hjS)
      (fun h => hjT ((Finset.mem_sort (· ≤ ·)).mp h)) hw
  · rw [inner_eq_zero_symm]
    exact inner_creationList_eq_zero_of_mem_notMem hAdAd hAAd
      ((Finset.mem_sort (· ≤ ·)).mpr hjT)
      (fun h => hjS ((Finset.mem_sort (· ≤ ·)).mp h)) hu

lemma inner_creationList_self
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {l : List (Fin N)} (hl : l.Nodup) {u w : V} (hw : w ∈ vacSubspace A) :
    ⟪creationList A l u, creationList A l w⟫_ℂ = ⟪u, w⟫_ℂ := by
  induction l with
  | nil =>
    simp [creationList_nil]
  | cons i t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hit, ht⟩ := hl
    rw [creationList_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_left]
    have hAw : A i ((A i).adjoint (creationList A t w)) = creationList A t w := by
      have hq : A i * (A i).adjoint = 1 - (A i).adjoint * A i := projQ_eq_one_sub_projP hAAd i
      calc A i ((A i).adjoint (creationList A t w))
          = (A i * (A i).adjoint) (creationList A t w) := rfl
        _ = (1 - (A i).adjoint * A i) (creationList A t w) := by rw [hq]
        _ = creationList A t w - (A i).adjoint (A i (creationList A t w)) := by
            simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp]
        _ = creationList A t w := by
            rw [A_creationList_apply_of_notMem hAAd hit hw, map_zero, sub_zero]
    rw [hAw]
    exact ih ht

lemma fock_orthonormal
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (vacSubspace A)) :
    Orthonormal ℂ (fun p : Finset (Fin N) × Fin m => creationProd A p.1 (b p.2 : V)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨S, r⟩ ⟨T, s⟩
  dsimp only
  by_cases hST : S = T
  · subst hST
    have hinner : ⟪creationProd A S (b r : V), creationProd A S (b s : V)⟫_ℂ =
        ⟪(b r : V), (b s : V)⟫_ℂ :=
      inner_creationList_self hAAd (S.sort_nodup (· ≤ ·)) (b s).2
    rw [hinner, ← Submodule.coe_inner (vacSubspace A) (b r) (b s), b.inner_eq_ite r s]
    simp
  · have hne : (S, r) ≠ (T, s) := fun h => hST (congrArg Prod.fst h)
    rw [if_neg hne]
    exact inner_creationProd_eq_zero_of_ne hAdAd hAAd hST (b r).2 (b s).2

/- Spectral projections and spanning -/

lemma specProjList_insert_of_notMem {a : Fin N} {l : List (Fin N)} (ha : a ∉ l)
    (S : Finset (Fin N)) :
    specProjList A l (insert a S) = specProjList A l S := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    have hia : i ≠ a := fun h => ha (by simp [h])
    have hat : a ∉ t := fun h => ha (by simp [h])
    simp only [specProjList, List.map_cons, List.prod_cons, projE, Finset.mem_insert, hia,
      false_or]
    exact congrArg _ (ih hat)

lemma sum_specProjList_powerset
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (l : List (Fin N)) (hl : l.Nodup) :
    ∑ S ∈ l.toFinset.powerset, specProjList A l S = 1 := by
  induction l with
  | nil =>
    simp [specProjList]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hat, ht⟩ := hl
    have ha_toFinset : a ∉ t.toFinset := by simpa using hat
    have hpow : (a :: t).toFinset.powerset =
        t.toFinset.powerset ∪ t.toFinset.powerset.image (insert a) := by
      rw [List.toFinset_cons, Finset.powerset_insert]
    have hdisj : Disjoint t.toFinset.powerset (t.toFinset.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powerset] at hS1
      rw [Finset.mem_image] at hS2
      obtain ⟨T, -, rfl⟩ := hS2
      exact ha_toFinset (hS1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (t.toFinset.powerset : Set (Finset (Fin N))) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : a ∉ S₁ := fun h => ha_toFinset ((Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁)) h)
      have h2 : a ∉ S₂ := fun h => ha_toFinset ((Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂)) h)
      have hErase := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using hErase
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum1 : ∑ S ∈ t.toFinset.powerset, specProjList A (a :: t) S =
        projQ A a * ∑ S ∈ t.toFinset.powerset, specProjList A t S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have haS : a ∉ S := fun h => ha_toFinset ((Finset.mem_powerset.mp hS) h)
      simp [specProjList, projE, haS]
    have hsum2 : ∑ S ∈ t.toFinset.powerset, specProjList A (a :: t) (insert a S) =
        projP A a * ∑ S ∈ t.toFinset.powerset, specProjList A t S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      have hcons : specProjList A (a :: t) (insert a S) =
          projP A a * specProjList A t (insert a S) := by
        simp [specProjList, projE]
      rw [hcons, specProjList_insert_of_notMem hat S]
    rw [hsum1, hsum2, ← add_mul, projQ_add_projP hAAd a, one_mul]
    exact ih ht

lemma sum_specProj
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0) :
    ∑ S : Finset (Fin N), specProj A S = 1 := by
  have h := sum_specProjList_powerset hAAd (List.finRange N) (List.nodup_finRange N)
  have htoFinset : (List.finRange N).toFinset = Finset.univ := by
    ext i
    simp [List.mem_finRange]
  rw [htoFinset, Finset.powerset_univ] at h
  exact h

lemma A_mul_specProjList_of_notMem_set
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {j : Fin N} {l : List (Fin N)} {S : Finset (Fin N)} (hjl : j ∈ l) (hjS : j ∉ S) :
    A j * specProjList A l S = 0 := by
  induction l with
  | nil =>
    cases hjl
  | cons i t ih =>
    simp only [specProjList, List.map_cons, List.prod_cons]
    by_cases hji : j = i
    · subst hji
      rw [← mul_assoc]
      have hE : projE A S j = projQ A j := by simp [projE, hjS]
      rw [hE, A_mul_projQ hAA j, zero_mul]
    · have hjt : j ∈ t := (List.mem_cons.mp hjl).resolve_left hji
      calc A j * (projE A S i * specProjList A t S)
          = (A j * projE A S i) * specProjList A t S := by rw [← mul_assoc]
        _ = (projE A S i * A j) * specProjList A t S := by rw [A_mul_projE_of_ne hAA hAAd S hji]
        _ = projE A S i * (A j * specProjList A t S) := by rw [mul_assoc]
        _ = 0 := by rw [ih hjt, mul_zero]

lemma A_mul_specProj_of_notMem
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {j : Fin N} {S : Finset (Fin N)} (hjS : j ∉ S) :
    A j * specProj A S = 0 :=
  A_mul_specProjList_of_notMem_set hAA hAAd (List.mem_finRange j) hjS

lemma projP_mul_specProjList_of_mem
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {j : Fin N} {l : List (Fin N)} {S : Finset (Fin N)} (hjl : j ∈ l) (hjS : j ∈ S) :
    projP A j * specProjList A l S = specProjList A l S := by
  induction l with
  | nil =>
    cases hjl
  | cons i t ih =>
    simp only [specProjList, List.map_cons, List.prod_cons]
    by_cases hji : j = i
    · subst hji
      rw [← mul_assoc]
      have hE : projE A S j = projP A j := by simp [projE, hjS]
      rw [hE, projP_mul_projP hAA hAAd j]
    · have hjt : j ∈ t := (List.mem_cons.mp hjl).resolve_left hji
      calc projP A j * (projE A S i * specProjList A t S)
          = (projP A j * projE A S i) * specProjList A t S := by rw [← mul_assoc]
        _ = (projE A S i * projP A j) * specProjList A t S := by
            rw [projP_mul_projE_of_ne hAA hAdAd hAAd S hji]
        _ = projE A S i * (projP A j * specProjList A t S) := by rw [mul_assoc]
        _ = projE A S i * specProjList A t S := by rw [ih hjt]

lemma projP_mul_specProj_of_mem
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {j : Fin N} {S : Finset (Fin N)} (hjS : j ∈ S) :
    projP A j * specProj A S = specProj A S :=
  projP_mul_specProjList_of_mem hAA hAdAd hAAd (List.mem_finRange j) hjS

lemma A_mul_annihilList (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (j : Fin N) (l : List (Fin N)) :
    A j * annihilList A l = ((-1 : ℂ) ^ l.length) • (annihilList A l * A j) := by
  induction l with
  | nil =>
    simp [annihilList_nil]
  | cons i t ih =>
    calc A j * annihilList A (i :: t)
        = (A j * annihilList A t) * A i := by rw [annihilList_cons, ← mul_assoc]
      _ = (((-1 : ℂ) ^ t.length) • (annihilList A t * A j)) * A i := by rw [ih]
      _ = ((-1 : ℂ) ^ t.length) • (annihilList A t * (A j * A i)) := by
          rw [smul_mul_assoc, mul_assoc]
      _ = ((-1 : ℂ) ^ t.length) • (annihilList A t * (-(A i * A j))) := by
          rw [mul_A_comm hAA j i]
      _ = (-((-1 : ℂ) ^ t.length)) • ((annihilList A t * A i) * A j) := by
          rw [mul_neg, smul_neg, ← neg_smul, ← mul_assoc]
      _ = ((-1 : ℂ) ^ (i :: t).length) • (annihilList A (i :: t) * A j) := by
          rw [List.length_cons, pow_succ', neg_one_mul, annihilList_cons]

lemma A_mul_annihilList_of_mem (hAA : ∀ i j, A i * A j + A j * A i = 0)
    {j : Fin N} {l : List (Fin N)} (hj : j ∈ l) :
    A j * annihilList A l = 0 := by
  induction l with
  | nil =>
    cases hj
  | cons i t ih =>
    rw [annihilList_cons, ← mul_assoc]
    rcases List.mem_cons.mp hj with rfl | hjt
    · rw [A_mul_annihilList hAA j t, smul_mul_assoc, mul_assoc, mul_A_self hAA j,
        mul_zero, smul_zero]
    · rw [ih hjt, zero_mul]

lemma annihilProd_specProj_mem_vacSubspace
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (S : Finset (Fin N)) (x : V) :
    annihilProd A S (specProj A S x) ∈ vacSubspace A := by
  rw [mem_vacSubspace_iff]
  intro j
  change (A j * annihilProd A S * specProj A S) x = 0
  by_cases hjS : j ∈ S
  · have hmem : j ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hjS
    rw [annihilProd, A_mul_annihilList_of_mem hAA hmem, zero_mul, zero_apply]
  · rw [annihilProd, A_mul_annihilList hAA j (S.sort (· ≤ ·)), smul_mul_assoc, mul_assoc,
      A_mul_specProj_of_notMem hAA hAAd hjS, mul_zero, smul_zero, zero_apply]

lemma prod_projP_mul_A_of_notMem
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {i : Fin N} {l : List (Fin N)} (hi : i ∉ l) :
    (l.map (projP A)).prod * A i = A i * (l.map (projP A)).prod := by
  induction l with
  | nil => simp
  | cons k t ih =>
    have hik : i ≠ k := fun h => hi (by simp [h])
    have hit : i ∉ t := fun h => hi (by simp [h])
    simp only [List.map_cons, List.prod_cons]
    calc (projP A k * (t.map (projP A)).prod) * A i
        = projP A k * ((t.map (projP A)).prod * A i) := by rw [mul_assoc]
      _ = projP A k * (A i * (t.map (projP A)).prod) := by rw [ih hit]
      _ = (projP A k * A i) * (t.map (projP A)).prod := by rw [← mul_assoc]
      _ = (A i * projP A k) * (t.map (projP A)).prod := by rw [← A_mul_projP_of_ne hAA hAAd hik]
      _ = A i * (projP A k * (t.map (projP A)).prod) := by rw [mul_assoc]

lemma creationList_mul_annihilList
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {l : List (Fin N)} (hl : l.Nodup) :
    creationList A l * annihilList A l = (l.map (projP A)).prod := by
  induction l with
  | nil =>
    simp [creationList_nil, annihilList_nil]
  | cons i t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hit, ht⟩ := hl
    calc creationList A (i :: t) * annihilList A (i :: t)
        = ((A i).adjoint * creationList A t) * (annihilList A t * A i) := by
            rw [creationList_cons, annihilList_cons]
      _ = (A i).adjoint * ((creationList A t * annihilList A t) * A i) := by
            simp only [mul_assoc]
      _ = (A i).adjoint * ((t.map (projP A)).prod * A i) := by rw [ih ht]
      _ = (A i).adjoint * (A i * (t.map (projP A)).prod) := by
            rw [prod_projP_mul_A_of_notMem hAA hAAd hit]
      _ = ((A i).adjoint * A i) * (t.map (projP A)).prod := by rw [← mul_assoc]
      _ = ((i :: t).map (projP A)).prod := by simp only [List.map_cons, List.prod_cons, projP]

lemma prod_projP_mul_specProj
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {S : Finset (Fin N)} {l : List (Fin N)} (hl : ∀ i ∈ l, i ∈ S) :
    (l.map (projP A)).prod * specProj A S = specProj A S := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have hiS : i ∈ S := hl i (by simp)
    have htS : ∀ k ∈ t, k ∈ S := fun k hk => hl k (by simp [hk])
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih htS, projP_mul_specProj_of_mem hAA hAdAd hAAd hiS]

lemma creationProd_mul_annihilProd_mul_specProj
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    (S : Finset (Fin N)) :
    creationProd A S * annihilProd A S * specProj A S = specProj A S := by
  change creationList A (S.sort (· ≤ ·)) * annihilList A (S.sort (· ≤ ·)) * specProj A S =
    specProj A S
  rw [creationList_mul_annihilList hAA hAAd (S.sort_nodup (· ≤ ·))]
  exact prod_projP_mul_specProj hAA hAdAd hAAd fun i hi => (Finset.mem_sort (· ≤ ·)).mp hi

lemma fock_span_eq_top
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (vacSubspace A)) :
    Submodule.span ℂ
      (Set.range (fun p : Finset (Fin N) × Fin m => creationProd A p.1 (b p.2 : V))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have hx : x = ∑ S : Finset (Fin N), specProj A S x := by
    calc x = (1 : V →L[ℂ] V) x := rfl
      _ = (∑ S : Finset (Fin N), specProj A S) x := by rw [sum_specProj hAAd]
      _ = ∑ S : Finset (Fin N), specProj A S x := by simp only [sum_apply]
  rw [hx]
  refine sum_mem fun S _ => ?_
  let vS : vacSubspace A := ⟨annihilProd A S (specProj A S x),
    annihilProd_specProj_mem_vacSubspace hAA hAAd S x⟩
  have hv_eq : (vS : V) = ∑ r : Fin m, b.repr vS r • (b r : V) := by
    have h := congrArg (vacSubspace A).subtype (b.sum_repr vS)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    exact h.symm
  have hSx : specProj A S x = ∑ r : Fin m, b.repr vS r • creationProd A S (b r : V) := by
    calc specProj A S x
        = (creationProd A S * annihilProd A S * specProj A S) x := by
            rw [creationProd_mul_annihilProd_mul_specProj hAA hAdAd hAAd S]
      _ = creationProd A S (vS : V) := rfl
      _ = creationProd A S (∑ r : Fin m, b.repr vS r • (b r : V)) := by rw [hv_eq]
      _ = ∑ r : Fin m, b.repr vS r • creationProd A S (b r : V) := by
            simp only [map_sum, map_smul]
  rw [hSx]
  refine sum_mem fun r _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(S, r), rfl⟩)

lemma finrank_eq_two_pow_mul_vac
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdAd : ∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0)
    (hAAd : ∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0) :
    Module.finrank ℂ V = 2 ^ N * Module.finrank ℂ (vacSubspace A) := by
  let b0 : OrthonormalBasis (Fin (Module.finrank ℂ (vacSubspace A))) ℂ (vacSubspace A) :=
    stdOrthonormalBasis ℂ (vacSubspace A)
  have hon := fock_orthonormal hAdAd hAAd b0
  have hsp := fock_span_eq_top hAA hAdAd hAAd b0
  let ob : OrthonormalBasis (Finset (Fin N) × Fin (Module.finrank ℂ (vacSubspace A))) ℂ V :=
    OrthonormalBasis.mk hon hsp.ge
  rw [Module.finrank_eq_card_basis ob.toBasis, Fintype.card_prod, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin]

end CAR

end OMA.S_mo_468328_proof

theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro N V _ _ _ A hAA hAdAd hAAd
  refine ⟨OMA.S_mo_468328_proof.finrank_eq_two_pow_mul_vac hAA hAdAd hAAd, fun m b => ?_⟩
  exact ⟨OMA.S_mo_468328_proof.fock_orthonormal hAdAd hAAd b,
    OMA.S_mo_468328_proof.fock_span_eq_top hAA hAdAd hAAd b⟩
