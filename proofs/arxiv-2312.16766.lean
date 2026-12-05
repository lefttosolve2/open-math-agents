import OMAStatements.S_arxiv_2312_16766

open scoped BigOperators

namespace OMA.S_arxiv_2312_16766

/-!
The trivial degree-zero module embeds into the scalar matrices of degree zero
in every truncated matrix representation. Multiplication by h tᴺ carries a
matrix in degree −N to the identity at degree zero. An extension to any
candidate injective vanishes at degree −N for large enough N, contradicting
injectivity on that embedded trivial module.
-/

private noncomputable abbrev trivial : Rep where
  V := ℂ
  proj i := if i = 0 then LinearMap.id else 0
  orthogonal := by
    intro i j v
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [hi]
    · by_cases hj : j = 0
      · subst j
        simp [hij]
      · simp [hij, hj]
  grading := by
    refine ⟨{0}, ?_, ?_⟩
    · intro i hi
      have h : i ≠ 0 := by simpa using hi
      simp [h]
    · simp
  act _ := 0
  shifts := by simp
  bracket := by simp

private abbrev Jet (N : ℕ) := Fin (N + 1) → Mat

private noncomputable def jetProj (N : ℕ) (i : ℤ) : Module.End ℂ (Jet N) where
  toFun f k := if i = -(k.val : ℤ) then f k else 0
  map_add' f g := by ext k a b; by_cases h : i = -(k.val : ℤ) <;> simp [h]
  map_smul' c f := by ext k a b; by_cases h : i = -(k.val : ℤ) <;> simp [h]

private noncomputable def coefficient (n : ℕ) (x f : Mat) : Mat :=
  x * f - if n = 0 then f * x else 0

private theorem coefficient_zero (n : ℕ) (x : Mat) : coefficient n x 0 = 0 := by
  by_cases h : n = 0 <;> simp [coefficient, h]

private noncomputable def jetAct (N n : ℕ) : Sl →ₗ[ℂ] Module.End ℂ (Jet N) where
  toFun x :=
    { toFun := fun f k =>
        if h : k.val + n < N + 1 then coefficient n x.val (f ⟨k.val + n, h⟩) else 0
      map_add' := by
        intro f g
        funext k
        dsimp only [Pi.add_apply]
        split_ifs with h
        · by_cases hn : n = 0 <;> simp [hn, coefficient, mul_add, add_mul] <;> abel
        · simp
      map_smul' := by
        intro c f
        funext k
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs with h
        · by_cases hn : n = 0 <;>
            simp [hn, coefficient, smul_sub]
        · simp }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro f
    funext k
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, Subtype.coe_mk]
    split_ifs with h
    · change coefficient n (x.val + y.val) _ = _
      by_cases hn : n = 0 <;> simp [hn, coefficient, mul_add, add_mul] <;> abel
    · simp
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro f
    funext k
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs with h
    · change coefficient n (c • x.val) _ = _
      by_cases hn : n = 0 <;>
        simp [hn, coefficient, smul_sub]
    · simp

private theorem coefficient_bracket (m n : ℕ) (x y f : Mat) :
    coefficient (m + n) (x * y - y * x) f =
      coefficient m x (coefficient n y f) - coefficient n y (coefficient m x f) := by
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
    simp [coefficient, hm, hn, Nat.add_eq_zero_iff] <;> noncomm_ring

private noncomputable def jet (N : ℕ) : Rep where
  V := Jet N
  proj := jetProj N
  orthogonal := by
    intro i j f
    funext k
    change (if i = -(k.val : ℤ) then (if j = -(k.val : ℤ) then f k else 0) else 0) = _
    by_cases hij : i = j
    · subst j
      by_cases h : i = -(k.val : ℤ) <;> simp [h, jetProj]
    · by_cases hi : i = -(k.val : ℤ) <;> by_cases hj : j = -(k.val : ℤ) <;>
        simp_all
  grading := by
    classical
    let S := Finset.univ.image (fun k : Fin (N + 1) => -(k.val : ℤ))
    refine ⟨S, ?_, ?_⟩
    · intro i hi
      apply LinearMap.ext
      intro f
      funext k
      have h : i ≠ -(k.val : ℤ) := fun he => hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, he.symm⟩)
      simp [jetProj, h]
    · intro f
      funext k
      rw [Finset.sum_apply]
      change (∑ i ∈ S, jetProj N i f k) = f k
      have h : -(k.val : ℤ) ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      simp [jetProj, Finset.sum_ite_eq', h]
  act := jetAct N
  shifts := by
    intro n x j f
    funext k
    by_cases h : k.val + n < N + 1
    · have hshift : j - (n : ℤ) = -((k.val + n : ℕ) : ℤ) ↔ j = -(k.val : ℤ) := by omega
      by_cases hj : j = -(k.val : ℤ)
      · simp only [jetProj, jetAct, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h,
          if_pos hj, hshift]
      · simp only [jetProj, jetAct, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h,
          if_neg hj, hshift, coefficient_zero]
    · simp only [jetProj, jetAct, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h, ite_self]
  bracket := by
    intro m n x y f
    funext k
    have hLie : (⁅x, y⁆ : Sl).val = x.val * y.val - y.val * x.val := rfl
    by_cases h : k.val + (m + n) < N + 1
    · have hm : k.val + m < N + 1 := by omega
      have hn : k.val + n < N + 1 := by omega
      have hmn : (k.val + m) + n < N + 1 := by omega
      have hnm : (k.val + n) + m < N + 1 := by omega
      have e₁ : (⟨k.val + m + n, hmn⟩ : Fin (N + 1)) = ⟨k.val + (m + n), h⟩ := by
        apply Fin.ext
        simp [Nat.add_comm, Nat.add_left_comm]
      have e₂ : (⟨k.val + n + m, hnm⟩ : Fin (N + 1)) = ⟨k.val + (m + n), h⟩ := by
        apply Fin.ext
        simp [Nat.add_comm, Nat.add_left_comm]
      simp only [jetAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        dif_pos h, dif_pos hm, dif_pos hn, dif_pos hmn, dif_pos hnm, e₁, e₂, hLie]
      exact coefficient_bracket m n x.val y.val _
    · have hmn : ¬ (k.val + m) + n < N + 1 := by omega
      have hnm : ¬ (k.val + n) + m < N + 1 := by omega
      by_cases hm : k.val + m < N + 1 <;> by_cases hn : k.val + n < N + 1 <;>
        simp only [jetAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, dif_neg h,
          dif_neg hmn, dif_neg hnm, hm, hn, dite_true, dite_false, coefficient_zero, sub_zero]

private noncomputable def scalarIn (N : ℕ) : Hom trivial (jet N) where
  map :=
    { toFun := fun c k => if k.val = 0 then c • (1 : Mat) else 0
      map_add' := by
        intro a b
        funext k
        change (if k.val = 0 then (a + b) • (1 : Mat) else 0) =
          (if k.val = 0 then a • (1 : Mat) else 0) + (if k.val = 0 then b • (1 : Mat) else 0)
        split_ifs <;> simp [add_smul]
      map_smul' := by
        intro a b
        funext k
        change (if k.val = 0 then (a * b) • (1 : Mat) else 0) =
          a • (if k.val = 0 then b • (1 : Mat) else 0)
        split_ifs <;> simp [mul_smul] }
  grade := by
    intro i c
    funext k
    change (if k.val = 0 then ((if i = 0 then LinearMap.id else 0 : Module.End ℂ ℂ) c) •
      (1 : Mat) else 0) = if i = -(k.val : ℤ) then
      (if k.val = 0 then c • (1 : Mat) else 0) else 0
    by_cases h : k.val = 0 <;> by_cases hi : i = 0 <;> simp [h, hi]
  equivariant := by
    intro n x c
    funext k
    change (if k.val = 0 then (0 : ℂ) • (1 : Mat) else 0) =
      if h : k.val + n < N + 1 then
        coefficient n x.val (if k.val + n = 0 then c • (1 : Mat) else 0) else 0
    simp only [zero_smul, ite_self]
    split_ifs with h hzero
    · have hn : n = 0 := by omega
      simp [coefficient, hn]
    · rw [coefficient_zero]
    · rfl

private theorem scalarIn_injective (N : ℕ) : Function.Injective (scalarIn N).map := by
  intro a b h
  have h' := congrFun (congrFun (congrFun h (0 : Fin (N + 1))) (0 : Fin 2)) (0 : Fin 2)
  change (a • (1 : Mat)) (0 : Fin 2) 0 = (b • (1 : Mat)) (0 : Fin 2) 0 at h'
  simpa [Matrix.smul_apply] using h'

private noncomputable def cartan : Sl :=
  ⟨Matrix.diagonal ![(1 : ℂ), -1], by
    change Matrix.trace (Matrix.diagonal ![(1 : ℂ), -1]) = 0
    simp [Fin.sum_univ_two]⟩

private theorem cartan_square : cartan.val * cartan.val = (1 : Mat) := by
  change Matrix.diagonal ![(1 : ℂ), -1] * Matrix.diagonal ![(1 : ℂ), -1] = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  fin_cases j <;> norm_num

private noncomputable def lastVector (N : ℕ) : (jet N).V :=
  fun k => if k.val = N then cartan.val else 0

private theorem lastVector_degree (N : ℕ) :
    (jet N).proj (-(N : ℤ)) (lastVector N) = lastVector N := by
  funext k
  change (if -(N : ℤ) = -(k.val : ℤ) then (if k.val = N then cartan.val else 0) else 0) =
    if k.val = N then cartan.val else 0
  by_cases h : k.val = N <;> simp [h]

private theorem lastVector_action (N : ℕ) (hN : 0 < N) :
    (jet N).act N cartan (lastVector N) = (scalarIn N).map 1 := by
  funext k
  change (if h : k.val + N < N + 1 then
    coefficient N cartan.val (if k.val + N = N then cartan.val else 0) else 0) =
    if k.val = 0 then (1 : ℂ) • (1 : Mat) else 0
  by_cases hk : k.val = 0
  · have h : k.val + N < N + 1 := by omega
    simp only [hk, zero_add, dif_pos h, ite_true, coefficient, if_neg (Nat.ne_of_gt hN),
      sub_zero, one_smul, cartan_square]
  · have h : ¬ k.val + N < N + 1 := by omega
    simp only [dif_neg h, if_neg hk]

theorem no_injective_embedding :
    ¬ ∃ (I : Rep) (f : Hom trivial I), Function.Injective f.map ∧ Injective I := by
  rintro ⟨I, f, hf, hI⟩
  obtain ⟨S, hS, _⟩ := I.grading
  let N := (∑ i ∈ S, i.natAbs) + 1
  have hN : 0 < N := by dsimp [N]; omega
  have hout : -(N : ℤ) ∉ S := by
    intro h
    have hle := Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) h
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hle
    dsimp [N] at hle
    omega
  obtain ⟨g, hg⟩ := hI trivial (jet N) (scalarIn N) f (scalarIn_injective N)
  have hvanish : g.map (lastVector N) = 0 := by
    calc
      g.map (lastVector N) = g.map ((jet N).proj (-(N : ℤ)) (lastVector N)) := by
        rw [lastVector_degree]
      _ = I.proj (-(N : ℤ)) (g.map (lastVector N)) := g.grade _ _
      _ = 0 := by rw [hS _ hout]; rfl
  have hzero : f.map 1 = 0 := by
    calc
      f.map 1 = g.map ((scalarIn N).map 1) := (hg 1).symm
      _ = I.act N cartan (g.map (lastVector N)) := by
        rw [← lastVector_action N hN, g.equivariant]
      _ = 0 := by rw [hvanish, map_zero]
  have : (1 : ℂ) = 0 := hf (hzero.trans f.map.map_zero.symm)
  exact one_ne_zero this

theorem no_highest_weight : ¬ Nonempty CPSHighestWeight := by
  rintro ⟨h⟩
  exact no_injective_embedding (h.enoughInjectives trivial)

end OMA.S_arxiv_2312_16766

open OMA.S_arxiv_2312_16766

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_16766.main) :=
  no_highest_weight
