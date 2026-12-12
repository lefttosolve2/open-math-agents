import OMAReductions.R_mo_93454_R1

-- Credit: @dywsy21

/- Diagonal unitaries isolate the permutation orbits of words. A single
unitary with no zero entries connects every orbit to a constant word and
the constant word to every orbit. Homogeneity lets us use these unitaries
in an SU-invariant subspace, in every positive dimension and every degree. -/

open OMA.S_mo_93454 Finset

namespace SymmetricSU

abbrev Word (N : Fin 1 → ℕ) (m : ℕ) := Fin m → MultiIdx N

variable {N : Fin 1 → ℕ} {m n : ℕ}

/-- The multiplicities of the letters of a word. -/
def weight (a : Word N m) (i : Fin (N 0)) : ℕ :=
  Fintype.card {k // a k 0 = i}

lemma weight_lt (a : Word N m) (i : Fin (N 0)) : weight a i < m + 1 := by
  apply Nat.lt_succ_of_le
  simpa only [weight, Fintype.card_fin] using Fintype.card_subtype_le (fun k => a k 0 = i)

lemma perm_of_weight {a b : Word N m} (h : weight b = weight a) :
    ∃ σ : Equiv.Perm (Fin m), b = fun k => a (σ k) := by
  let e (i : Fin (N 0)) : {k // b k 0 = i} ≃ {k // a k 0 = i} :=
    Fintype.equivOfCardEq (congrFun h i)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext k i
  rw [Subsingleton.elim i 0]
  exact (Equiv.ofFiberEquiv_map e k).symm

lemma value_of_weight (T : SymPower N m) {a b : Word N m} (h : weight b = weight a) :
    T.val b = T.val a := by
  obtain ⟨σ, rfl⟩ := perm_of_weight h
  exact congrFun (T.property σ) a

lemma mul_star_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz]
  simp

/-- A scalar multiple of any unitary matrix of positive size lies in SU. -/
lemma normalize (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ g : SU n, g.val.val = z • A := by
  have hd : ‖A.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hA)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq A.det⁻¹ hn
  have hnorm : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, hz, norm_inv, hd, inv_one]
  have hu : z • A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_star_one hnorm, one_smul]
    exact hA.2
  refine ⟨z, norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero), ⟨⟨z • A, hu⟩, ?_⟩, rfl⟩
  change (z • A).det = 1
  rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀]
  exact norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)

/-- Rotate the line of constant vectors by i and fix its orthogonal complement.
Every entry then has imaginary part 1/n. -/
lemma mixing (hn : 0 < n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      ∀ i j, A i j ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let c : ℂ := (Complex.I - 1) / n
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => c
  have hc : c + star c + n * (c * star c) = 0 := by
    simp only [c, Complex.star_def, map_div₀, map_sub, Complex.conj_I, map_one, map_natCast]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  refine ⟨1 + B, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_add, star_one, add_mul, one_mul, mul_add, mul_one]
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.star_apply, B, Matrix.of_apply,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination hc
  · intro i j h
    have him := congrArg Complex.im h
    by_cases hij : i = j <;>
      simp [B, c, hij, hn.ne'] at him

def Stable (W : Submodule ℂ (SymPower N m)) : Prop :=
  ∀ g : ProductSU N, ∀ T ∈ W, symRep N m g T ∈ W

variable {W : Submodule ℂ (SymPower N m)}

/-- Homogeneity removes the scalar used to normalize the determinant. -/
lemma unitary_action (hn : 0 < N 0) (hW : Stable W)
    {A : Matrix (Fin (N 0)) (Fin (N 0)) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin (N 0)) ℂ) {T : SymPower N m} (hT : T ∈ W) :
    ∃ U ∈ W, ∀ a : Word N m, U.val a =
      ∑ b : Word N m, (∏ k, A (a k 0) (b k 0)) * T.val b := by
  obtain ⟨z, hz, g, hg⟩ := normalize hn hA
  let G : ProductSU N := Function.update (1 : ProductSU N) 0 g
  have hG : G 0 = g := Function.update_self ..
  refine ⟨(z ^ m)⁻¹ • symRep N m G T, W.smul_mem _ (hW G T hT), ?_⟩
  intro a
  change (z ^ m)⁻¹ * (∑ b : Word N m,
    (∏ k, ∏ i : Fin 1, (G i).val.val (a k i) (b k i)) * T.val b) = _
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hz), Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_one, hG, hg, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, mul_assoc]

/-- A phase in one coordinate reads off its multiplicity. -/
lemma phase_action (hn : 0 < N 0) (hW : Stable W) (p : Fin (N 0))
    {z : ℂ} (hz : ‖z‖ = 1) {T : SymPower N m} (hT : T ∈ W) :
    ∃ U ∈ W, ∀ a : Word N m, U.val a = z ^ weight a p * T.val a := by
  let d (i : Fin (N 0)) : ℂ := if i = p then z else 1
  have hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin (N 0)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    apply mul_star_one
    by_cases hip : i = p <;> simp [d, hip, hz]
  obtain ⟨U, hU, h⟩ := unitary_action hn hW hd hT
  refine ⟨U, hU, fun a => ?_⟩
  rw [h, sum_eq_single_of_mem a (mem_univ _)]
  · simp only [Matrix.diagonal_apply_eq, d, ← prod_filter, prod_const, weight,
      Fintype.card_subtype]
  · intro b _ hba
    have hne : ∃ k, a k 0 ≠ b k 0 := by
      by_contra! he
      apply hba
      funext k i
      rw [Subsingleton.elim i 0]
      exact (he k).symm
    obtain ⟨k, hk⟩ := hne
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ k) (Matrix.diagonal_apply_ne d hk)) _

/-- Extract a single weight from a vector in the subspace. For each unwanted
word, subtract a multiple of the vector from a diagonal translate. This keeps
the desired coefficient nonzero and preserves all previously obtained zeros. -/
lemma extract (hn : 0 < N 0) (hW : Stable W) {T : SymPower N m} (hT : T ∈ W)
    (a : Word N m) (ha : T.val a ≠ 0) :
    ∃ E ∈ W, ∀ b : Word N m, E.val b = if weight b = weight a then 1 else 0 := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (m + 1)
  have aux (s : Finset (Word N m)) :
      ∃ U ∈ W, U.val a ≠ 0 ∧ ∀ b ∈ s, weight b ≠ weight a → U.val b = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨T, hT, ha, by simp⟩
    | @insert b s _ ih =>
      obtain ⟨U, hU, hua, hs⟩ := ih
      by_cases hb : weight b = weight a
      · refine ⟨U, hU, hua, fun c hc hca => hs c ?_ hca⟩
        exact (mem_insert.mp hc).resolve_left (fun h => hca (by rw [h, hb]))
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hb
      obtain ⟨V, hV, hv⟩ := phase_action hn hW p (hz.norm'_eq_one (Nat.succ_ne_zero m)) hU
      refine ⟨V - z ^ weight b p • U, W.sub_mem hV (W.smul_mem _ hU), ?_, ?_⟩
      · change V.val a - z ^ weight b p * U.val a ≠ 0
        rw [hv, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr fun he =>
          hp (hz.pow_inj (weight_lt b p) (weight_lt a p) he.symm)) hua
      · intro c hc hca
        change V.val c - z ^ weight b p * U.val c = 0
        rw [hv]
        rcases mem_insert.mp hc with rfl | hc
        · exact sub_self _
        · rw [hs c hc hca, mul_zero, mul_zero, sub_self]
  obtain ⟨U, hU, hua, hs⟩ := aux univ
  refine ⟨(U.val a)⁻¹ • U, W.smul_mem _ hU, fun b => ?_⟩
  change (U.val a)⁻¹ * U.val b = _
  split_ifs with hb
  · rw [value_of_weight U hb, inv_mul_cancel₀ hua]
  · rw [hs b (mem_univ _) hb, mul_zero]

/-- At a constant word all contributions from a given orbit coincide, so
their sum cannot cancel. -/
lemma to_pure (hn : 0 < N 0) (hW : Stable W)
    {A : Matrix (Fin (N 0)) (Fin (N 0)) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin (N 0)) ℂ) (ha : ∀ i j, A i j ≠ 0)
    {E : SymPower N m} (hE : E ∈ W) (a : Word N m)
    (he : ∀ b, E.val b = if weight b = weight a then 1 else 0) (x : MultiIdx N) :
    ∃ U ∈ W, U.val (fun _ => x) ≠ 0 := by
  classical
  obtain ⟨U, hU, hu⟩ := unitary_action hn hW hA hE
  let s := univ.filter fun b : Word N m => weight b = weight a
  let f (b : Word N m) := ∏ k, A (x 0) (b k 0)
  have hs : s.Nonempty := ⟨a, by simp [s]⟩
  have hsum : U.val (fun _ => x) = (s.card : ℂ) * f a := by
    calc
      _ = ∑ b ∈ s, f b := by
        rw [hu]
        simp only [s, sum_filter, f, he, mul_ite, mul_one, mul_zero]
      _ = ∑ _b ∈ s, f a := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨σ, hσ⟩ := perm_of_weight (mem_filter.mp hb).2
        rw [hσ]
        exact Fintype.prod_equiv σ _ _ fun _ => rfl
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine ⟨U, hU, ?_⟩
  rw [hsum]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')
    (prod_ne_zero_iff.mpr fun _ _ => ha _ _)

/-- The orbit of a constant word is a singleton. Its translate has every
coefficient nonzero whenever the relevant column has no zero entry. -/
lemma from_pure (hn : 0 < N 0) (hW : Stable W)
    {A : Matrix (Fin (N 0)) (Fin (N 0)) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin (N 0)) ℂ) (ha : ∀ i j, A i j ≠ 0)
    {E : SymPower N m} (hE : E ∈ W) (x : MultiIdx N)
    (he : ∀ b, E.val b = if weight b = weight (fun _ : Fin m => x) then 1 else 0) :
    ∃ U ∈ W, ∀ a : Word N m, U.val a ≠ 0 := by
  classical
  obtain ⟨U, hU, hu⟩ := unitary_action hn hW hA hE
  refine ⟨U, hU, fun a => ?_⟩
  rw [hu, sum_eq_single_of_mem (fun _ : Fin m => x) (mem_univ _)]
  · rw [he, if_pos rfl, mul_one]
    exact prod_ne_zero_iff.mpr fun _ _ => ha _ _
  · intro b _ hb
    have h : weight b ≠ weight (fun _ : Fin m => x) := by
      intro heq
      obtain ⟨σ, hσ⟩ := perm_of_weight heq
      exact hb hσ
    rw [he, if_neg h, mul_zero]

/-- Remove one orbit at a time from the support of an arbitrary tensor. -/
lemma span_orbits (h : ∀ a : Word N m, ∃ E ∈ W,
    ∀ b, E.val b = if weight b = weight a then 1 else 0) : W = ⊤ := by
  classical
  have aux (s : Finset (Word N m)) :
      ∀ T : SymPower N m, (∀ b, b ∉ s → T.val b = 0) → T ∈ W := by
    induction s using Finset.induction_on with
    | empty =>
      intro T hT
      have ht : T = 0 := Subtype.ext (funext fun b => hT b (by simp))
      rw [ht]
      exact W.zero_mem
    | @insert a s _ ih =>
      intro T hT
      obtain ⟨E, hE, he⟩ := h a
      apply (W.sub_mem_iff_left (W.smul_mem (T.val a) hE)).mp
      apply ih
      intro b hb
      change T.val b - T.val a * E.val b = 0
      rw [he]
      split_ifs with hba
      · rw [value_of_weight T hba, mul_one, sub_self]
      · have hne : b ≠ a := fun e => hba (congrArg weight e)
        rw [hT b (by simp [hne, hb]), mul_zero, sub_self]
  exact Submodule.eq_top_iff'.mpr fun T => aux univ T (by simp)

theorem irreducible (hn : 0 < N 0) (m : ℕ) : IsIrreducibleRep (symRep N m) := by
  let x : MultiIdx N := fun i => ⟨0, by rw [Subsingleton.elim i 0]; exact hn⟩
  constructor
  · let T : SymPower N m := ⟨fun _ => 1, fun _ => rfl⟩
    refine ⟨⟨T, 0, fun h => ?_⟩⟩
    exact one_ne_zero (congrFun (congrArg Subtype.val h) (fun _ => x) : (1 : ℂ) = 0)
  · intro W hW
    by_cases hw : W = ⊥
    · exact Or.inl hw
    right
    obtain ⟨T, hT, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    have ht : T.val ≠ (0 : SymPower N m).val := fun h => hne (Subtype.ext h)
    obtain ⟨a, ha⟩ := Function.ne_iff.mp ht
    obtain ⟨E, hE, he⟩ := extract hn hW hT a ha
    obtain ⟨A, hA, hall⟩ := mixing hn
    obtain ⟨U, hU, hu⟩ := to_pure hn hW hA hall hE a he x
    obtain ⟨P, hP, hp⟩ := extract hn hW hU (fun _ => x) hu
    obtain ⟨V, hV, hv⟩ := from_pure hn hW hA hall hP x hp
    exact span_orbits fun b => extract hn hW hV b (hv b)

end SymmetricSU

theorem OMA.solution : OMA.R_mo_93454_R1.H2 := by
  intro N hn m _
  exact SymmetricSU.irreducible hn m
