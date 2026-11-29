import OMAStatements.S_mo_461987
import Mathlib

-- Problem mo-461987: a normal finite-index subgroup H of G' need not contain the derived subgroup of any
-- finite-index subgroup of G.
-- Upstream: statements/mo-461987.lean (declaration OMA.S_mo_461987.main)
--
-- Counterexample (Yves Cornulier's comment on the question): the restricted central product of
-- infinitely many dihedral groups of order 8, realised as the Heisenberg-type group on
-- (ℕ →₀ 𝔽₂) × (ℕ →₀ 𝔽₂) × 𝔽₂ with (a, b, z) * (a', b', z') = (a + a', b + b', z + z' + ⟨b, a'⟩).
--  * Every commutator lies in the two-element subgroup {(0, 0, z)}, so G' is finite and H = 1 has
--    finite index in G'.
--  * A finite-index subgroup K is never abelian: pigeonholing the cosets of X_i = (e_i, 0, 0) and
--    Y_i = (0, e_i, 0) gives i < j < k with X_i⁻¹ X_j and Y_i⁻¹ Y_k in K, and these two elements do
--    not commute because ⟨e_i + e_k, e_i + e_j⟩ = 1.

namespace MO461987

noncomputable section

/-- Pairing `∑ₖ b k * a k` of two finitely supported sequences over `ZMod 2`. -/
def pair (b a : ℕ →₀ ZMod 2) : ZMod 2 := b.sum fun k x => x * a k

lemma pair_add_right (b a a' : ℕ →₀ ZMod 2) : pair b (a + a') = pair b a + pair b a' := by
  unfold pair
  rw [← Finsupp.sum_add]
  congr 1
  funext k x
  simp [mul_add]

lemma pair_add_left (b b' a : ℕ →₀ ZMod 2) : pair (b + b') a = pair b a + pair b' a := by
  unfold pair
  rw [Finsupp.sum_add_index']
  · intro k; simp
  · intro k x y; ring

lemma pair_zero_left (a : ℕ →₀ ZMod 2) : pair 0 a = 0 := by simp [pair]

lemma pair_zero_right (b : ℕ →₀ ZMod 2) : pair b 0 = 0 := by simp [pair]

lemma pair_neg_left (b a : ℕ →₀ ZMod 2) : pair (-b) a = - pair b a := by
  have h := pair_add_left b (-b) a
  rw [add_neg_cancel, pair_zero_left] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma pair_neg_right (b a : ℕ →₀ ZMod 2) : pair b (-a) = - pair b a := by
  have h := pair_add_right b a (-a)
  rw [add_neg_cancel, pair_zero_right] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma pair_single_left (k : ℕ) (c : ZMod 2) (a : ℕ →₀ ZMod 2) :
    pair (Finsupp.single k c) a = c * a k := by
  simp [pair]

/-- The infinite central product of copies of the dihedral group of order `8`, presented as a
Heisenberg-type group on `(ℕ →₀ 𝔽₂)² × 𝔽₂`. -/
structure HG where
  a : ℕ →₀ ZMod 2
  b : ℕ →₀ ZMod 2
  z : ZMod 2

lemma HG.ext' {x y : HG} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.z = y.z) : x = y := by
  cases x; cases y; simp only [HG.mk.injEq]; exact ⟨h1, h2, h3⟩

instance : Mul HG := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.z + y.z + pair x.b y.a⟩⟩
instance : One HG := ⟨⟨0, 0, 0⟩⟩
instance : Inv HG := ⟨fun x => ⟨-x.a, -x.b, -x.z + pair x.b x.a⟩⟩

@[simp] lemma mul_a (x y : HG) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : HG) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_z (x y : HG) : (x * y).z = x.z + y.z + pair x.b y.a := rfl
@[simp] lemma one_a : (1 : HG).a = 0 := rfl
@[simp] lemma one_b : (1 : HG).b = 0 := rfl
@[simp] lemma one_z : (1 : HG).z = 0 := rfl
@[simp] lemma inv_a (x : HG) : x⁻¹.a = -x.a := rfl
@[simp] lemma inv_b (x : HG) : x⁻¹.b = -x.b := rfl
@[simp] lemma inv_z (x : HG) : x⁻¹.z = -x.z + pair x.b x.a := rfl

instance : Group HG := Group.ofLeftAxioms
  (fun x y w => by
    refine HG.ext' ?_ ?_ ?_
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [mul_z, mul_b, mul_a, pair_add_left, pair_add_right]; ring)
  (fun x => by
    refine HG.ext' ?_ ?_ ?_
    · simp
    · simp
    · simp [pair_zero_left])
  (fun x => by
    refine HG.ext' ?_ ?_ ?_
    · simp
    · simp
    · simp only [mul_z, inv_z, inv_b, one_z, pair_neg_left]; ring)

/-- The centre-like subgroup `{(0, 0, z)}`. -/
def Zsub : Subgroup HG where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

lemma comm_le : commutator HG ≤ Zsub := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  refine ⟨?_, ?_⟩
  · simp [commutatorElement_def]
  · simp [commutatorElement_def]

instance : Finite Zsub := by
  refine Finite.of_injective (fun x : Zsub => (x : HG).z) ?_
  rintro ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩ h
  simp only at h
  apply Subtype.ext
  refine HG.ext' ?_ ?_ ?_
  · exact hx1.trans hy1.symm
  · exact hx2.trans hy2.symm
  · exact h

instance : Finite (commutator HG) :=
  Finite.of_injective (Subgroup.inclusion comm_le) (Subgroup.inclusion_injective comm_le)

def X (i : ℕ) : HG := ⟨Finsupp.single i 1, 0, 0⟩
def Y (i : ℕ) : HG := ⟨0, Finsupp.single i 1, 0⟩

lemma not_comm (i j k : ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (X i)⁻¹ * X j * ((Y i)⁻¹ * Y k) ≠ (Y i)⁻¹ * Y k * ((X i)⁻¹ * X j) := by
  intro h
  have hz := congrArg HG.z h
  simp only [mul_z, inv_z, inv_b, inv_a, mul_a, mul_b, X, Y, neg_zero, pair_zero_left,
    pair_zero_right, zero_add, add_zero, pair_add_left, pair_add_right, pair_neg_left,
    pair_neg_right, pair_single_left] at hz
  simp [hij, hik.symm, hjk.symm] at hz

theorem not_virt_abelian (K : Subgroup HG) (hK : K.FiniteIndex) : ¬ ⁅K, K⁆ ≤ ⊥ := by
  intro hle
  have : Finite (HG ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let f : ℕ → (HG ⧸ K) × (HG ⧸ K) := fun i => ((X i : HG ⧸ K), (Y i : HG ⧸ K))
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  obtain ⟨i, hi⟩ := hinf.nonempty
  obtain ⟨j, hj, hij⟩ := hinf.exists_gt i
  obtain ⟨k, hk, hjk⟩ := hinf.exists_gt j
  have hfi : f i = f j := (Set.mem_preimage.mp hi).trans (Set.mem_preimage.mp hj).symm
  have hfk : f i = f k := (Set.mem_preimage.mp hi).trans (Set.mem_preimage.mp hk).symm
  have hu : (X i)⁻¹ * X j ∈ K := QuotientGroup.eq.mp (congrArg Prod.fst hfi)
  have hw : (Y i)⁻¹ * Y k ∈ K := QuotientGroup.eq.mp (congrArg Prod.snd hfk)
  have h1 := hle (Subgroup.commutator_mem_commutator hu hw)
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
  exact not_comm i j k hij.ne (by omega) hjk.ne h1

end

end MO461987

/-- It is not true that for every group `G` and every normal subgroup `H` of finite index in
the derived subgroup `G'`, some finite-index subgroup `K` of `G` has derived subgroup contained
in `H`. -/
theorem OMA.solution : type_of% @OMA.S_mo_461987.main := by
  intro h
  obtain ⟨K, hK, hle⟩ := h MO461987.HG ⊥ bot_le (by rw [Subgroup.bot_subgroupOf]; infer_instance)
    (by rw [Subgroup.bot_subgroupOf]; infer_instance)
  exact MO461987.not_virt_abelian K hK hle

