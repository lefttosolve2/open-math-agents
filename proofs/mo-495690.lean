import OMAStatements.S_mo_495690
import Mathlib

/-!
# Disproof of MathOverflow 495690 Question 1

We construct an explicit finite counterexample with `p = 7` and `q = 3`.
Let `F = GaloisField 3 6` (`|F| = 729 = 3^6`) and let `lam ∈ Fˣ` have order `7`.
Over `F`, define a 3-step nilpotent 3-group `K0` of order `3^18` on `F × F × F`
via the cocycle of `4 × 4` Frobenius-twisted unitriangular matrices, with multiplication
`(x₁, a₁, b₁) * (x₂, a₂, b₂) = (x₁ + x₂, a₁ + a₂ + x₁ x₂^3, b₁ + b₂ + x₁ a₂^3 + a₁ x₂^9)`.
Let `G0 = K0 ⋊ ZMod 7`, where `t ∈ ZMod 7` scales `(x, a, b)` by `(lam^t, lam^(4t), lam^(13t))`.
Then `G0` is a Frobenius group with Sylow 3-kernel `K = K0`, complement `P ≅ C_7`, and
chief factor `V = A / B = K / [K, K] ≅ F`. Its `P`-centralizer in `GL(V)` is `Fˣ`, whose
Hall `π`-subgroup `C` for `π = {r ∈ π(3^6 - 1) | r ≥ 7} = {7, 13}` is cyclic of order `91`.

If `G0` embedded into a Frobenius group `G_hat` with kernel `K_hat ≅ K0` and complement
`C_hat ≅ C_{91}`, Sylow conjugation places the image of `P` inside `C_hat`, so an element
`σ ∈ C_hat` of order `13` induces a fixed-point-free automorphism `α` of `K0` commuting with
the `ZMod 7`-action. By irreducibility of the `F_3[lam]`-modules, `α` acts on `K0 / [K0, K0]`
as multiplication by `ξ ≠ 1` (`ξ^13 = 1`) and on `[K0, K0] / Z(K0)` as multiplication by `ξ^4`.
Evaluating `α` on `[⟨0, lam, 0⟩, ⟨1, 0, 0⟩] = ⟨0, 0, lam - lam^3⟩` yields `ξ^13 * (lam - lam^3)`
`= lam - lam^3`, giving a nontrivial fixed point of `α`, a contradiction.
-/

namespace OMA.Mo495690

abbrev F : Type := GaloisField 3 6

noncomputable instance : Fintype F := Fintype.ofFinite F
noncomputable instance : DecidableEq F := Classical.decEq F

section FieldFacts

lemma card_F : Fintype.card F = 729 := by
  simpa using GaloisField.card 3 6 (by norm_num)

lemma card_F_units : Fintype.card Fˣ = 728 := by
  rw [Fintype.card_units, card_F]

lemma three_eq_zero_F : (3 : F) = 0 := by
  have hchar : CharP F 3 := inferInstance
  exact CharP.cast_eq_zero F 3

lemma add_pow_three (x y : F) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h3 := three_eq_zero_F
  linear_combination (x ^ 2 * y + x * y ^ 2) * h3

lemma add_pow_nine (x y : F) : (x + y) ^ 9 = x ^ 9 + y ^ 9 := by
  calc (x + y) ^ 9 = ((x + y) ^ 3) ^ 3 := by ring
    _ = (x ^ 3 + y ^ 3) ^ 3 := by rw [add_pow_three]
    _ = (x ^ 3) ^ 3 + (y ^ 3) ^ 3 := add_pow_three _ _
    _ = x ^ 9 + y ^ 9 := by ring

lemma finrank_F : Module.finrank (ZMod 3) F = 6 := by
  have hcard : Fintype.card F = (Fintype.card (ZMod 3)) ^ Module.finrank (ZMod 3) F :=
    Module.card_eq_pow_finrank (K := ZMod 3) (V := F)
  rw [card_F, ZMod.card] at hcard
  have h3 : (3 : ℕ) ^ 6 = 3 ^ Module.finrank (ZMod 3) F := by
    rw [← hcard]
    norm_num
  exact Nat.pow_right_injective (by norm_num) h3.symm

lemma exists_lam : ∃ u : Fˣ, orderOf u = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hdvd : 7 ∣ Fintype.card Fˣ := by rw [card_F_units]; norm_num
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 7 hdvd
  exact ⟨u, hu⟩

noncomputable def lamUnit : Fˣ := Classical.choose exists_lam

noncomputable def lam : F := (lamUnit : F)

lemma orderOf_lamUnit : orderOf lamUnit = 7 := Classical.choose_spec exists_lam

lemma lam_pow_seven : lam ^ 7 = 1 := by
  have h : lamUnit ^ 7 = 1 := orderOf_lamUnit ▸ pow_orderOf_eq_one lamUnit
  simpa [lam] using congrArg Units.val h

lemma lam_pow_ne_one {m : ℕ} (hm : ¬ 7 ∣ m) : lam ^ m ≠ 1 := by
  intro h
  have hu : lamUnit ^ m = 1 := Units.ext (by simpa [lam] using h)
  have hdvd : orderOf lamUnit ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hu
  rw [orderOf_lamUnit] at hdvd
  exact hm hdvd

lemma lam_ne_zero : lam ≠ 0 := Units.ne_zero lamUnit

lemma lam_ne_one : lam ≠ 1 := by
  simpa using lam_pow_ne_one (m := 1) (by norm_num)

lemma lam_sq_ne_one : lam ^ 2 ≠ 1 := lam_pow_ne_one (m := 2) (by norm_num)

lemma lam_three_ne_lam : lam ^ 3 ≠ lam := by
  intro h
  apply lam_sq_ne_one
  have h1 : lam * lam ^ 2 = lam * 1 := by simpa [pow_succ'] using h
  exact mul_left_cancel₀ lam_ne_zero h1

lemma lam_pow_eight : lam ^ 8 = lam := by
  calc lam ^ 8 = lam ^ 7 * lam := by ring
    _ = lam := by rw [lam_pow_seven, one_mul]

lemma lam_pow_nine : lam ^ 9 = lam ^ 2 := by
  calc lam ^ 9 = lam ^ 7 * lam ^ 2 := by ring
    _ = lam ^ 2 := by rw [lam_pow_seven, one_mul]

lemma lam_pow_mod_seven (m : ℕ) : lam ^ m = lam ^ (m % 7) := by
  conv_lhs => rw [← Nat.div_add_mod m 7]
  rw [pow_add, pow_mul, lam_pow_seven, one_pow, one_mul]

lemma lam_pow_zmod_add (t₁ t₂ : ZMod 7) :
    lam ^ (t₁ + t₂).val = lam ^ t₁.val * lam ^ t₂.val := by
  rw [← pow_add, lam_pow_mod_seven (t₁ + t₂).val, lam_pow_mod_seven (t₁.val + t₂.val)]
  congr 1
  simp [ZMod.val_add]

lemma lam_pow_mul_zmod_add (c : ℕ) (t₁ t₂ : ZMod 7) :
    lam ^ (c * (t₁ + t₂).val) = lam ^ (c * t₁.val) * lam ^ (c * t₂.val) := by
  rw [mul_comm c (t₁ + t₂).val, mul_comm c t₁.val, mul_comm c t₂.val]
  rw [pow_mul, pow_mul, pow_mul, lam_pow_zmod_add, mul_pow]

lemma adjoin_lam_eq_top : Algebra.adjoin (ZMod 3) ({lam} : Set F) = ⊤ := by
  let S : Subalgebra (ZMod 3) F := Algebra.adjoin (ZMod 3) {lam}
  letI : Fintype S := Fintype.ofFinite S
  have hlamS : lam ∈ S := Algebra.subset_adjoin (Set.mem_singleton lam)
  have hcardS : Fintype.card S = 3 ^ Module.finrank (ZMod 3) S := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := S)
    simpa [ZMod.card] using h
  let US : Subgroup Fˣ :=
    { carrier := {u : Fˣ | (u : F) ∈ S}
      mul_mem' := fun {u₁ u₂} h₁ h₂ => S.mul_mem h₁ h₂
      one_mem' := S.one_mem
      inv_mem' := fun {u} hu => by
        have h728 : u ^ 728 = 1 := by
          rw [← card_F_units]
          exact pow_card_eq_one (x := u)
        have hinv : u⁻¹ = u ^ 727 := by
          apply mul_left_cancel (a := u)
          rw [mul_inv_cancel, ← pow_succ', h728]
        change ((u⁻¹ : Fˣ) : F) ∈ S
        rw [hinv, Units.val_pow_eq_pow_val]
        exact S.pow_mem hu 727 }
  let eUS : US ≃ {s : S // s ≠ 0} :=
    { toFun := fun u => ⟨⟨(u.1 : F), u.2⟩, fun h => u.1.ne_zero (congrArg Subtype.val h)⟩
      invFun := fun s => ⟨Units.mk0 s.1.1 (fun h => s.2 (Subtype.ext h)), s.1.2⟩
      left_inv := fun _ => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hcard_nz : Fintype.card {s : S // s ≠ 0} + 1 = Fintype.card S := by
    let eOpt : Option {s : S // s ≠ 0} ≃ S :=
      { toFun := fun o => match o with | none => 0 | some s => s.1
        invFun := fun s => if h : s = 0 then none else some ⟨s, h⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some s => simp [s.2]
        right_inv := fun s => by
          by_cases h : s = 0 <;> simp [h] }
    rw [← Fintype.card_congr eOpt, Fintype.card_option]
  have hcardUS : Nat.card US = 3 ^ Module.finrank (ZMod 3) S - 1 := by
    rw [Nat.card_congr eUS, Nat.card_eq_fintype_card]
    omega
  have hdvd728 : Nat.card US ∣ 728 := by
    rw [← card_F_units, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card US
  have h7dvd : 7 ∣ Nat.card US := by
    have hlamUS : lamUnit ∈ US := hlamS
    have hsub : Subgroup.zpowers lamUnit ≤ US := Subgroup.zpowers_le.mpr hlamUS
    have hdvd := Subgroup.card_dvd_of_le hsub
    rwa [Nat.card_zpowers, orderOf_lamUnit] at hdvd
  rw [hcardUS] at hdvd728 h7dvd
  have hle : Module.finrank (ZMod 3) S ≤ 6 := by
    have hle' := Submodule.finrank_le (Subalgebra.toSubmodule S)
    rwa [finrank_F] at hle'
  have hpos : 0 < Module.finrank (ZMod 3) S := by
    by_contra h0
    have hz : Module.finrank (ZMod 3) S = 0 := by omega
    rw [hz] at hcardS
    have h0S : (0 : S) ≠ 1 := zero_ne_one
    have : 2 ≤ Fintype.card S := Fintype.one_lt_card_iff.mpr ⟨0, 1, h0S⟩
    omega
  have hrank6 : Module.finrank (ZMod 3) S = 6 := by
    interval_cases hr : Module.finrank (ZMod 3) S
    · norm_num at h7dvd
    · norm_num at h7dvd
    · norm_num at h7dvd
    · norm_num at hdvd728
    · norm_num at hdvd728
    · rfl
  have hsub_top : Subalgebra.toSubmodule S = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank6.trans finrank_F.symm)
  ext x
  constructor
  · intro _; trivial
  · intro _
    change x ∈ Subalgebra.toSubmodule S
    rw [hsub_top]
    trivial

lemma adjoin_lam4_eq_top : Algebra.adjoin (ZMod 3) ({lam ^ 4} : Set F) = ⊤ := by
  have hlam : lam ∈ Algebra.adjoin (ZMod 3) ({lam ^ 4} : Set F) := by
    have hmem : lam ^ 4 ∈ Algebra.adjoin (ZMod 3) ({lam ^ 4} : Set F) :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    have hpow := pow_mem hmem 2
    have heq : (lam ^ 4) ^ 2 = lam := by
      calc (lam ^ 4) ^ 2 = lam ^ 8 := by ring
        _ = lam := lam_pow_eight
    rwa [heq] at hpow
  have hle : Algebra.adjoin (ZMod 3) ({lam} : Set F) ≤ Algebra.adjoin (ZMod 3) ({lam ^ 4} : Set F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hlam)
  rw [adjoin_lam_eq_top, top_le_iff] at hle
  exact hle

lemma adjoin_lam13_eq_top : Algebra.adjoin (ZMod 3) ({lam ^ 13} : Set F) = ⊤ := by
  have hlam : lam ∈ Algebra.adjoin (ZMod 3) ({lam ^ 13} : Set F) := by
    have hmem : lam ^ 13 ∈ Algebra.adjoin (ZMod 3) ({lam ^ 13} : Set F) :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    have hpow := pow_mem hmem 6
    have heq : (lam ^ 13) ^ 6 = lam := by
      calc (lam ^ 13) ^ 6 = (lam ^ 7) ^ 11 * lam := by ring
        _ = lam := by rw [lam_pow_seven, one_pow, one_mul]
    rwa [heq] at hpow
  have hle : Algebra.adjoin (ZMod 3) ({lam} : Set F) ≤ Algebra.adjoin (ZMod 3) ({lam ^ 13} : Set F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hlam)
  rw [adjoin_lam_eq_top, top_le_iff] at hle
  exact hle

lemma addMonoidHom_zmod3_smul (f : F →+ F) (c : ZMod 3) (x : F) :
    f (c • x) = c • f x := by
  fin_cases c
  · change f ((0 : ZMod 3) • x) = (0 : ZMod 3) • f x; simp
  · change f ((1 : ZMod 3) • x) = (1 : ZMod 3) • f x; simp
  · change f ((2 : ZMod 3) • x) = (2 : ZMod 3) • f x
    have h2 : (2 : ZMod 3) = 1 + 1 := by decide
    rw [h2, add_smul, one_smul, map_add, add_smul, one_smul]

lemma mul_closed_subalgebra_eq_top {f : F →+ F}
    {μ : F} (hμ_gen : Algebra.adjoin (ZMod 3) ({μ} : Set F) = ⊤)
    (hcomm : ∀ x : F, f (μ * x) = μ * f x) :
    ∀ z x : F, f (z * x) = z * f x := by
  let A : Subalgebra (ZMod 3) F :=
    { carrier := {z : F | ∀ x : F, f (z * x) = z * f x}
      mul_mem' := fun {a b} ha hb x => by
        rw [mul_assoc, ha, hb, mul_assoc]
      one_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by
        rw [add_mul, map_add, ha, hb, add_mul]
      zero_mem' := fun x => by simp
      algebraMap_mem' := fun c x => by
        change f ((algebraMap (ZMod 3) F c) * x) = (algebraMap (ZMod 3) F c) * f x
        rw [← Algebra.smul_def, ← Algebra.smul_def, addMonoidHom_zmod3_smul] }
  have hμA : μ ∈ A := hcomm
  have htop : Algebra.adjoin (ZMod 3) ({μ} : Set F) ≤ A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hμA)
  rw [hμ_gen, top_le_iff] at htop
  intro z x
  have hz : z ∈ A := htop ▸ Algebra.mem_top
  exact hz x

lemma zmod_subspace_eq_top_of_mul {W : Submodule (ZMod 3) F} (hne : W ≠ ⊥)
    {μ : F} (hμ_gen : Algebra.adjoin (ZMod 3) ({μ} : Set F) = ⊤)
    (hclosed : ∀ x ∈ W, μ * x ∈ W) : W = ⊤ := by
  obtain ⟨x0, hx0_mem, hx0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let A : Subalgebra (ZMod 3) F :=
    { carrier := {z : F | ∀ y ∈ W, z * y ∈ W}
      mul_mem' := fun {a b} ha hb y hy => by
        rw [mul_assoc]
        exact ha _ (hb _ hy)
      one_mem' := fun y hy => by simpa using hy
      add_mem' := fun {a b} ha hb y hy => by
        simpa [add_mul] using W.add_mem (ha _ hy) (hb _ hy)
      zero_mem' := fun y _ => by simp
      algebraMap_mem' := fun c y hy => by
        change (algebraMap (ZMod 3) F c) * y ∈ W
        rw [← Algebra.smul_def]
        exact W.smul_mem c hy }
  have hμA : μ ∈ A := hclosed
  have htop : Algebra.adjoin (ZMod 3) ({μ} : Set F) ≤ A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hμA)
  rw [hμ_gen, top_le_iff] at htop
  rw [eq_top_iff]
  intro y _
  have hz : y * x0⁻¹ ∈ A := htop ▸ Algebra.mem_top
  have hmem : (y * x0⁻¹) * x0 ∈ W := hz x0 hx0_mem
  simpa [mul_assoc, inv_mul_cancel₀ hx0_ne] using hmem

end FieldFacts

section GroupK0

structure K0 : Type where
  x : F
  a : F
  b : F

lemma K0.ext {u v : K0} (hx : u.x = v.x) (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u; cases v; simp_all

noncomputable instance : One K0 := ⟨⟨0, 0, 0⟩⟩

noncomputable instance : Mul K0 :=
  ⟨fun u v => ⟨u.x + v.x, u.a + v.a + u.x * v.x ^ 3, u.b + v.b + u.x * v.a ^ 3 + u.a * v.x ^ 9⟩⟩

noncomputable instance : Inv K0 :=
  ⟨fun u => ⟨-u.x, -u.a + u.x ^ 4, -u.b + u.x * u.a ^ 3 - u.x ^ 13 + u.a * u.x ^ 9⟩⟩

lemma K0_one_x : (1 : K0).x = 0 := rfl
lemma K0_one_a : (1 : K0).a = 0 := rfl
lemma K0_one_b : (1 : K0).b = 0 := rfl

lemma K0_mul_x (u v : K0) : (u * v).x = u.x + v.x := rfl
lemma K0_mul_a (u v : K0) : (u * v).a = u.a + v.a + u.x * v.x ^ 3 := rfl
lemma K0_mul_b (u v : K0) :
    (u * v).b = u.b + v.b + u.x * v.a ^ 3 + u.a * v.x ^ 9 := rfl

lemma K0_inv_x (u : K0) : u⁻¹.x = -u.x := rfl
lemma K0_inv_a (u : K0) : u⁻¹.a = -u.a + u.x ^ 4 := rfl
lemma K0_inv_b (u : K0) :
    u⁻¹.b = -u.b + u.x * u.a ^ 3 - u.x ^ 13 + u.a * u.x ^ 9 := rfl

noncomputable instance : Group K0 where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc u v w := by
    apply K0.ext
    · simp only [K0_mul_x]; ring
    · simp only [K0_mul_x, K0_mul_a, add_pow_three]; ring
    · simp only [K0_mul_x, K0_mul_a, K0_mul_b, add_pow_three, add_pow_nine]; ring
  one_mul u := by
    apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b, K0_one_x, K0_one_a, K0_one_b]
  mul_one u := by
    apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b, K0_one_x, K0_one_a, K0_one_b]
  inv_mul_cancel u := by
    apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b, K0_inv_x, K0_inv_a, K0_inv_b,
      K0_one_x, K0_one_a, K0_one_b] <;> ring

noncomputable def equivProdK0 : K0 ≃ F × F × F where
  toFun u := (u.x, u.a, u.b)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype K0 := Fintype.ofEquiv (F × F × F) equivProdK0.symm

lemma card_K0 : Fintype.card K0 = 3 ^ 18 := by
  rw [Fintype.card_congr equivProdK0, Fintype.card_prod, Fintype.card_prod, card_F]
  norm_num

lemma K0_comm_x (u v : K0) : (u * v * u⁻¹ * v⁻¹).x = 0 := by
  let c := u * v * u⁻¹ * v⁻¹
  have h : c * (v * u) = u * v := by
    change (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v
    group
  have hx := congrArg K0.x h
  rw [K0_mul_x c (v * u), K0_mul_x v u, K0_mul_x u v] at hx
  linear_combination hx

lemma K0_comm_a (u v : K0) : (u * v * u⁻¹ * v⁻¹).a = u.x * v.x ^ 3 - v.x * u.x ^ 3 := by
  let c := u * v * u⁻¹ * v⁻¹
  have h : c * (v * u) = u * v := by
    change (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v
    group
  have ha := congrArg K0.a h
  rw [K0_mul_a c (v * u), K0_mul_x v u, K0_mul_a v u, K0_mul_a u v] at ha
  have hcx : c.x = 0 := K0_comm_x u v
  rw [hcx] at ha
  linear_combination ha

lemma K0_comm_of_x_eq_zero {u v : K0} (hu : u.x = 0) :
    u * v * u⁻¹ * v⁻¹ = ⟨0, 0, u.a * v.x ^ 9 - v.x * u.a ^ 3⟩ := by
  have hmul : u * v = ⟨0, 0, u.a * v.x ^ 9 - v.x * u.a ^ 3⟩ * (v * u) := by
    apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b, hu] <;> ring
  calc u * v * u⁻¹ * v⁻¹ = (u * v) * (v * u)⁻¹ := by group
    _ = ⟨0, 0, u.a * v.x ^ 9 - v.x * u.a ^ 3⟩ := by rw [hmul, mul_inv_cancel_right]

lemma mem_center_K0_iff (u : K0) : u ∈ Subgroup.center K0 ↔ u.x = 0 ∧ u.a = 0 := by
  constructor
  · intro hu
    rw [Subgroup.mem_center_iff] at hu
    have h1 := congrArg K0.b (hu ⟨0, 1, 0⟩)
    simp only [K0_mul_b] at h1
    have hx9 : u.x ^ 9 = u.x := by linear_combination h1
    have hlam := congrArg K0.b (hu ⟨0, lam, 0⟩)
    simp only [K0_mul_b] at hlam
    have hlam' : lam * u.x ^ 9 = u.x * lam ^ 3 := by linear_combination hlam
    rw [hx9] at hlam'
    have hux : u.x = 0 := by
      by_contra hne
      have h3 : lam ^ 3 = lam := mul_left_cancel₀ hne (by linear_combination -hlam')
      exact lam_three_ne_lam h3
    have ha1 := congrArg K0.b (hu ⟨1, 0, 0⟩)
    simp only [K0_mul_b, hux] at ha1
    have ha3 : u.a ^ 3 = u.a := by linear_combination ha1
    have ha2 := congrArg K0.b (hu ⟨lam, 0, 0⟩)
    simp only [K0_mul_b, hux] at ha2
    have ha2' : lam ^ 2 * u.a = lam * u.a := by
      have ha2'' : u.a * lam ^ 9 = lam * u.a ^ 3 := by linear_combination -ha2
      rw [ha3, lam_pow_nine] at ha2''
      linear_combination ha2''
    have hua : u.a = 0 := by
      by_contra hne
      have hsq : lam ^ 2 = lam := mul_right_cancel₀ hne ha2'
      have h1' : lam = 1 := mul_left_cancel₀ lam_ne_zero (by simpa [sq, mul_one] using hsq)
      exact lam_ne_one h1'
    exact ⟨hux, hua⟩
  · rintro ⟨hx, ha⟩
    rw [Subgroup.mem_center_iff]
    intro v
    apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b, hx, ha] <;> ring

noncomputable def act (t : ZMod 7) (u : K0) : K0 :=
  ⟨lam ^ t.val * u.x, lam ^ (4 * t.val) * u.a, lam ^ (13 * t.val) * u.b⟩

lemma act_zero (u : K0) : act 0 u = u := by
  simp [act]

lemma act_add (t₁ t₂ : ZMod 7) (u : K0) : act (t₁ + t₂) u = act t₁ (act t₂ u) := by
  apply K0.ext
  · simp [act, lam_pow_zmod_add, mul_assoc]
  · simp [act, lam_pow_mul_zmod_add, mul_assoc]
  · simp [act, lam_pow_mul_zmod_add, mul_assoc]

noncomputable def actHom (t : ZMod 7) : K0 →* K0 where
  toFun := act t
  map_one' := by apply K0.ext <;> simp [act, K0_one_x, K0_one_a, K0_one_b]
  map_mul' u v := by apply K0.ext <;> simp [act, K0_mul_x, K0_mul_a, K0_mul_b] <;> ring

lemma act_mul (t : ZMod 7) (u v : K0) : act t (u * v) = act t u * act t v :=
  (actHom t).map_mul u v

lemma act_one (t : ZMod 7) : act t 1 = 1 :=
  (actHom t).map_one

lemma act_inv (t : ZMod 7) (u : K0) : act t u⁻¹ = (act t u)⁻¹ :=
  (actHom t).map_inv u

lemma act_fpf {t : ZMod 7} (ht : t ≠ 0) {u : K0} (hfix : act t u = u) : u = 1 := by
  have hval_ne : t.val ≠ 0 := by
    intro h0
    apply ht
    exact ZMod.val_injective 7 (by simpa using h0)
  have hlt : t.val < 7 := ZMod.val_lt t
  have hndvd1 : ¬ 7 ∣ t.val := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval_ne) hlt
  have hndvd4 : ¬ 7 ∣ 4 * t.val := by
    intro hd
    rcases (by norm_num : Nat.Prime 7).dvd_mul.mp hd with h4 | ht7
    · norm_num at h4
    · exact hndvd1 ht7
  have hndvd13 : ¬ 7 ∣ 13 * t.val := by
    intro hd
    rcases (by norm_num : Nat.Prime 7).dvd_mul.mp hd with h13 | ht7
    · norm_num at h13
    · exact hndvd1 ht7
  have hx : lam ^ t.val * u.x = u.x := congrArg K0.x hfix
  have ha : lam ^ (4 * t.val) * u.a = u.a := congrArg K0.a hfix
  have hb : lam ^ (13 * t.val) * u.b = u.b := congrArg K0.b hfix
  have hux : u.x = 0 := by
    by_contra h0
    exact lam_pow_ne_one hndvd1 (mul_right_cancel₀ h0 (by simpa [one_mul] using hx))
  have hua : u.a = 0 := by
    by_contra h0
    exact lam_pow_ne_one hndvd4 (mul_right_cancel₀ h0 (by simpa [one_mul] using ha))
  have hub : u.b = 0 := by
    by_contra h0
    exact lam_pow_ne_one hndvd13 (mul_right_cancel₀ h0 (by simpa [one_mul] using hb))
  apply K0.ext <;> simp [hux, hua, hub, K0_one_x, K0_one_a, K0_one_b]

noncomputable def B0 : Subgroup K0 where
  carrier := {u : K0 | u.x = 0}
  mul_mem' {u v} hu hv := by
    change u.x = 0 at hu
    change v.x = 0 at hv
    change (u * v).x = 0
    rw [K0_mul_x, hu, hv, add_zero]
  one_mem' := K0_one_x
  inv_mem' {u} hu := by
    change u.x = 0 at hu
    change u⁻¹.x = 0
    rw [K0_inv_x, hu, neg_zero]

noncomputable def C_comm : Subgroup K0 :=
  Subgroup.closure {z : K0 | ∃ g h : K0, z = g * h * g⁻¹ * h⁻¹}

lemma act_mem_C_comm (t : ZMod 7) {u : K0} (hu : u ∈ C_comm) : act t u ∈ C_comm := by
  have hle : C_comm ≤ C_comm.comap (actHom t) := by
    unfold C_comm
    rw [Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    change actHom t (g * h * g⁻¹ * h⁻¹) ∈ C_comm
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact Subgroup.subset_closure ⟨actHom t g, actHom t h, rfl⟩
  exact hle hu

lemma C_comm_eq_B0 : C_comm = B0 := by
  apply le_antisymm
  · unfold C_comm
    rw [Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    exact K0_comm_x g h
  · let Wb : Submodule (ZMod 3) F :=
      { carrier := {b : F | (⟨0, 0, b⟩ : K0) ∈ C_comm}
        zero_mem' := show (⟨0, 0, 0⟩ : K0) ∈ C_comm from C_comm.one_mem
        add_mem' := fun {b₁ b₂} h₁ h₂ => by
          have hmul := C_comm.mul_mem h₁ h₂
          have heq : (⟨0, 0, b₁⟩ : K0) * ⟨0, 0, b₂⟩ = ⟨0, 0, b₁ + b₂⟩ := by
            apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b]
          rwa [heq] at hmul
        smul_mem' := fun c b hb => by
          change (⟨0, 0, c • b⟩ : K0) ∈ C_comm
          fin_cases c
          · change (⟨0, 0, (0 : ZMod 3) • b⟩ : K0) ∈ C_comm
            simpa using show (⟨0, 0, 0⟩ : K0) ∈ C_comm from C_comm.one_mem
          · change (⟨0, 0, (1 : ZMod 3) • b⟩ : K0) ∈ C_comm; simpa using hb
          · change (⟨0, 0, (2 : ZMod 3) • b⟩ : K0) ∈ C_comm
            have h2 : (2 : ZMod 3) = 1 + 1 := by decide
            rw [h2, add_smul, one_smul]
            have hmul := C_comm.mul_mem hb hb
            have heq : (⟨0, 0, b⟩ : K0) * ⟨0, 0, b⟩ = ⟨0, 0, b + b⟩ := by
              apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b]
            rwa [heq] at hmul }
    have hWb_ne : Wb ≠ ⊥ := by
      intro hbot
      have hcomm : (⟨0, lam, 0⟩ : K0) * ⟨1, 0, 0⟩ * (⟨0, lam, 0⟩)⁻¹ * (⟨1, 0, 0⟩)⁻¹ ∈ C_comm :=
        Subgroup.subset_closure ⟨⟨0, lam, 0⟩, ⟨1, 0, 0⟩, rfl⟩
      rw [K0_comm_of_x_eq_zero rfl] at hcomm
      have hmem : lam * 1 ^ 9 - 1 * lam ^ 3 ∈ Wb := hcomm
      rw [hbot] at hmem
      simp only [Submodule.mem_bot, one_pow, mul_one, one_mul] at hmem
      exact lam_three_ne_lam (by linear_combination -hmem)
    have hWb_mul : ∀ b ∈ Wb, lam ^ 13 * b ∈ Wb := by
      intro b hb
      have ha1 := act_mem_C_comm 1 hb
      have hv1 : (1 : ZMod 7).val = 1 := rfl
      change (⟨0, 0, lam ^ 13 * b⟩ : K0) ∈ C_comm
      simpa [act, hv1] using ha1
    have hWb_top : Wb = ⊤ := zmod_subspace_eq_top_of_mul hWb_ne adjoin_lam13_eq_top hWb_mul
    have hb_all : ∀ b : F, (⟨0, 0, b⟩ : K0) ∈ C_comm := by
      intro b
      have hb : b ∈ Wb := hWb_top ▸ Submodule.mem_top
      exact hb
    let Wa : Submodule (ZMod 3) F :=
      { carrier := {a : F | ∃ b : F, (⟨0, a, b⟩ : K0) ∈ C_comm}
        zero_mem' := ⟨0, show (⟨0, 0, 0⟩ : K0) ∈ C_comm from C_comm.one_mem⟩
        add_mem' := fun {a₁ a₂} ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ => by
          refine ⟨b₁ + b₂, ?_⟩
          have hmul := C_comm.mul_mem h₁ h₂
          have heq : (⟨0, a₁, b₁⟩ : K0) * ⟨0, a₂, b₂⟩ = ⟨0, a₁ + a₂, b₁ + b₂⟩ := by
            apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b]
          rwa [heq] at hmul
        smul_mem' := fun c a ⟨b, hb⟩ => by
          change ∃ b' : F, (⟨0, c • a, b'⟩ : K0) ∈ C_comm
          fin_cases c
          · exact ⟨0, by
              change (⟨0, (0 : ZMod 3) • a, 0⟩ : K0) ∈ C_comm
              simpa using show (⟨0, 0, 0⟩ : K0) ∈ C_comm from C_comm.one_mem⟩
          · exact ⟨b, by change (⟨0, (1 : ZMod 3) • a, b⟩ : K0) ∈ C_comm; simpa using hb⟩
          · refine ⟨b + b, ?_⟩
            change (⟨0, (2 : ZMod 3) • a, b + b⟩ : K0) ∈ C_comm
            have h2 : (2 : ZMod 3) = 1 + 1 := by decide
            rw [h2, add_smul, one_smul]
            have hmul := C_comm.mul_mem hb hb
            have heq : (⟨0, a, b⟩ : K0) * ⟨0, a, b⟩ = ⟨0, a + a, b + b⟩ := by
              apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b]
            rwa [heq] at hmul }
    have hWa_ne : Wa ≠ ⊥ := by
      intro hbot
      let z := (⟨1, 0, 0⟩ : K0) * ⟨lam, 0, 0⟩ * (⟨1, 0, 0⟩)⁻¹ * (⟨lam, 0, 0⟩)⁻¹
      have hz : z ∈ C_comm := Subgroup.subset_closure ⟨⟨1, 0, 0⟩, ⟨lam, 0, 0⟩, rfl⟩
      have hzx : z.x = 0 := K0_comm_x _ _
      have hza : z.a = lam ^ 3 - lam := by
        rw [K0_comm_a]
        ring
      have hz_eq : z = ⟨0, lam ^ 3 - lam, z.b⟩ := by apply K0.ext <;> simp [hzx, hza]
      rw [hz_eq] at hz
      have hmem : lam ^ 3 - lam ∈ Wa := ⟨z.b, hz⟩
      rw [hbot] at hmem
      simp only [Submodule.mem_bot] at hmem
      exact lam_three_ne_lam (sub_eq_zero.mp hmem)
    have hWa_mul : ∀ a ∈ Wa, lam ^ 4 * a ∈ Wa := by
      intro a ⟨b, hb⟩
      have ha1 := act_mem_C_comm 1 hb
      have hv1 : (1 : ZMod 7).val = 1 := rfl
      change act 1 ⟨0, a, b⟩ ∈ C_comm at ha1
      refine ⟨lam ^ 13 * b, ?_⟩
      simpa [act, hv1] using ha1
    have hWa_top : Wa = ⊤ := zmod_subspace_eq_top_of_mul hWa_ne adjoin_lam4_eq_top hWa_mul
    intro u hu
    have hux : u.x = 0 := hu
    have hua : u.a ∈ Wa := hWa_top ▸ Submodule.mem_top
    obtain ⟨b', hb'⟩ := hua
    have hdiff : (⟨0, 0, u.b - b'⟩ : K0) ∈ C_comm := hb_all (u.b - b')
    have hprod := C_comm.mul_mem hb' hdiff
    have heq : (⟨0, u.a, b'⟩ : K0) * ⟨0, 0, u.b - b'⟩ = u := by
      apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b, hux] <;> ring
    rwa [heq] at hprod

end GroupK0

section GroupG0

structure G0 : Type where
  k : K0
  t : ZMod 7

lemma G0.ext {g₁ g₂ : G0} (hk : g₁.k = g₂.k) (ht : g₁.t = g₂.t) : g₁ = g₂ := by
  cases g₁; cases g₂; simp_all

noncomputable instance : One G0 := ⟨⟨1, 0⟩⟩

noncomputable instance : Mul G0 := ⟨fun g₁ g₂ => ⟨g₁.k * act g₁.t g₂.k, g₁.t + g₂.t⟩⟩

noncomputable instance : Inv G0 := ⟨fun g => ⟨act (-g.t) g.k⁻¹, -g.t⟩⟩

lemma G0_one_k : (1 : G0).k = 1 := rfl
lemma G0_one_t : (1 : G0).t = 0 := rfl
lemma G0_mul_k (g₁ g₂ : G0) : (g₁ * g₂).k = g₁.k * act g₁.t g₂.k := rfl
lemma G0_mul_t (g₁ g₂ : G0) : (g₁ * g₂).t = g₁.t + g₂.t := rfl
lemma G0_inv_k (g : G0) : g⁻¹.k = act (-g.t) g.k⁻¹ := rfl
lemma G0_inv_t (g : G0) : g⁻¹.t = -g.t := rfl

noncomputable instance : Group G0 where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc g₁ g₂ g₃ := by
    apply G0.ext
    · simp only [G0_mul_k, G0_mul_t, act_mul, act_add, mul_assoc]
    · simp only [G0_mul_t, add_assoc]
  one_mul g := by
    apply G0.ext <;> simp [G0_mul_k, G0_mul_t, G0_one_k, G0_one_t, act_zero]
  mul_one g := by
    apply G0.ext <;> simp [G0_mul_k, G0_mul_t, G0_one_k, G0_one_t, act_one]
  inv_mul_cancel g := by
    apply G0.ext
    · simp only [G0_mul_k, G0_inv_k, G0_inv_t, G0_one_k]
      rw [← act_mul, inv_mul_cancel, act_one]
    · simp [G0_mul_t, G0_inv_t, G0_one_t]

noncomputable def equivProdG0 : G0 ≃ K0 × ZMod 7 where
  toFun g := (g.k, g.t)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype G0 := Fintype.ofEquiv (K0 × ZMod 7) equivProdG0.symm

lemma card_G0 : Fintype.card G0 = 3 ^ 18 * 7 := by
  rw [Fintype.card_congr equivProdG0, Fintype.card_prod, card_K0, ZMod.card]

noncomputable def K_sub : Subgroup G0 where
  carrier := {g : G0 | g.t = 0}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change g₁.t = 0 at h₁
    change g₂.t = 0 at h₂
    change (g₁ * g₂).t = 0
    rw [G0_mul_t, h₁, h₂, add_zero]
  one_mem' := G0_one_t
  inv_mem' {g} hg := by
    change g.t = 0 at hg
    change g⁻¹.t = 0
    rw [G0_inv_t, hg, neg_zero]

noncomputable def P_sub : Subgroup G0 where
  carrier := {g : G0 | g.k = 1}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change g₁.k = 1 at h₁
    change g₂.k = 1 at h₂
    change (g₁ * g₂).k = 1
    rw [G0_mul_k, h₁, h₂, act_one, mul_one]
  one_mem' := G0_one_k
  inv_mem' {g} hg := by
    change g.k = 1 at hg
    change g⁻¹.k = 1
    rw [G0_inv_k, hg, inv_one, act_one]

noncomputable def B_sub : Subgroup G0 where
  carrier := {g : G0 | g.t = 0 ∧ g.k.x = 0}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨by change g₁.t + g₂.t = 0; rw [h₁.1, h₂.1, add_zero], ?_⟩
    change (g₁ * g₂).k.x = 0
    rw [G0_mul_k, h₁.1, act_zero, K0_mul_x, h₁.2, h₂.2, add_zero]
  one_mem' := ⟨G0_one_t, K0_one_x⟩
  inv_mem' {g} hg := by
    refine ⟨by change -g.t = 0; rw [hg.1, neg_zero], ?_⟩
    change g⁻¹.k.x = 0
    rw [G0_inv_k, hg.1, neg_zero, act_zero, K0_inv_x, hg.2, neg_zero]

lemma K_sub_normal : K_sub.Normal := by
  constructor
  intro n hn g
  change (g * n * g⁻¹).t = 0
  have hnt : n.t = 0 := hn
  simp [G0_mul_t, G0_inv_t, hnt]

instance B_sub_normal : B_sub.Normal := by
  constructor
  intro b hb g
  have hbt : b.t = 0 := hb.1
  have hbx : b.k.x = 0 := hb.2
  refine ⟨by simp [G0_mul_t, G0_inv_t, hbt], ?_⟩
  have hk : (g * b * g⁻¹).k = g.k * act g.t b.k * g.k⁻¹ := by
    simp only [G0_mul_k, G0_mul_t, G0_inv_k, hbt, add_zero, ← act_add]
    have h0 : g.t + -g.t = 0 := add_neg_cancel g.t
    rw [h0, act_zero]
  change (g * b * g⁻¹).k.x = 0
  rw [hk, K0_mul_x, K0_mul_x, K0_inv_x]
  have hactx : (act g.t b.k).x = 0 := by simp [act, hbx]
  rw [hactx]
  ring

noncomputable def K_equiv_K0 : K_sub ≃* K0 where
  toFun g := g.1.k
  invFun u := ⟨⟨u, 0⟩, rfl⟩
  left_inv g := Subtype.ext (by apply G0.ext; rfl; exact g.2.symm)
  right_inv _ := rfl
  map_mul' g₁ g₂ := by
    have ht1 : g₁.1.t = 0 := g₁.2
    simp [G0_mul_k, ht1, act_zero]

lemma card_K_sub : Nat.card K_sub = 3 ^ 18 := by
  rw [Nat.card_congr K_equiv_K0.toEquiv, Nat.card_eq_fintype_card, card_K0]

noncomputable def P_equiv_ZMod7 : Multiplicative (ZMod 7) ≃* P_sub where
  toFun m := ⟨⟨1, m.toAdd⟩, rfl⟩
  invFun p := Multiplicative.ofAdd p.1.t
  left_inv _ := rfl
  right_inv p := Subtype.ext (by apply G0.ext; exact p.2.symm; rfl)
  map_mul' m₁ m₂ := Subtype.ext (by apply G0.ext <;> simp [G0_mul_k, G0_mul_t, act_one])

lemma card_P_sub : Nat.card P_sub = 7 := by
  rw [Nat.card_congr P_equiv_ZMod7.symm.toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

lemma isCyclic_P_sub : IsCyclic P_sub := by
  have : IsAddCyclic (ZMod 7) := inferInstance
  have : IsCyclic (Multiplicative (ZMod 7)) := inferInstance
  exact isCyclic_of_surjective P_equiv_ZMod7 P_equiv_ZMod7.surjective

lemma conj_p1_k (u : K0) :
    (⟨1, 1⟩ : G0) * ⟨u, 0⟩ * (⟨1, 1⟩ : G0)⁻¹ = ⟨act 1 u, 0⟩ := by
  apply G0.ext
  · simp only [G0_mul_k, G0_mul_t, G0_inv_k, add_zero, one_mul, ← act_add]
    have h1 : (1 : ZMod 7) + -1 = 0 := add_neg_cancel 1
    rw [h1, act_zero, inv_one, mul_one]
  · simp [G0_mul_t, G0_inv_t]

lemma frobenius_G0 : OMA.S_mo_495690.IsFrobeniusGroupWith G0 K_sub P_sub := by
  refine ⟨K_sub_normal, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_K_sub]; norm_num
  · rw [card_P_sub]; norm_num
  · rw [disjoint_iff]
    apply eq_bot_iff.mpr
    rintro g ⟨hgK, hgP⟩
    have ht : g.t = 0 := hgK
    have hk : g.k = 1 := hgP
    exact Subgroup.mem_bot.mpr (G0.ext hk ht)
  · rw [eq_top_iff]
    intro g _
    have hsplit : g = ⟨g.k, 0⟩ * ⟨1, g.t⟩ := by
      apply G0.ext <;> simp [G0_mul_k, G0_mul_t, act_one]
    rw [hsplit]
    exact Subgroup.mul_mem_sup (show (⟨g.k, 0⟩ : G0) ∈ K_sub from rfl)
      (show (⟨1, g.t⟩ : G0) ∈ P_sub from rfl)
  · intro g hgP x hxP hconj
    have hgk_ne : g.k ≠ 1 := hgP
    have hxk : x.k = 1 := hxP
    have hck : (g * x * g⁻¹).k = 1 := hconj
    have hcalc : (g * x * g⁻¹).k = g.k * (act x.t g.k)⁻¹ := by
      simp only [G0_mul_k, G0_mul_t, G0_inv_k, hxk, act_one, mul_one, ← act_add]
      have hxt : g.t + x.t + -g.t = x.t := by abel
      rw [hxt, act_inv]
    rw [hcalc] at hck
    have hfix : act x.t g.k = g.k := by
      have h1 : g.k * (act x.t g.k)⁻¹ * act x.t g.k = 1 * act x.t g.k := congrArg (· * act x.t g.k) hck
      simpa [mul_assoc] using h1.symm
    have hxt0 : x.t = 0 := by
      by_contra hne
      exact hgk_ne (act_fpf hne hfix)
    exact G0.ext hxk hxt0

lemma sylow_K_sub : ∃ S : Sylow 3 G0, (S : Subgroup G0) = K_sub := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hPgrp : IsPGroup 3 K_sub := IsPGroup.iff_card.mpr ⟨18, by rw [card_K_sub]⟩
  obtain ⟨S, hKS⟩ := hPgrp.exists_le_sylow
  refine ⟨S, le_antisymm ?_ hKS⟩
  have hScard_eq : Nat.card S = 3 ^ 18 := by
    have hdvdG : Nat.card S ∣ Nat.card G0 := Subgroup.card_subgroup_dvd_card (S : Subgroup G0)
    rw [Nat.card_eq_fintype_card (α := G0), card_G0] at hdvdG
    obtain ⟨m, hm⟩ := S.2.exists_card_eq
    have hm18 : 3 ^ m ∣ 3 ^ 18 * 7 := hm ▸ hdvdG
    have hcop : Nat.Coprime (3 ^ m) 7 := Nat.Coprime.pow_left m (by norm_num)
    have hm_dvd : 3 ^ m ∣ 3 ^ 18 := hcop.dvd_of_dvd_mul_right hm18
    have h3gt : 1 < 3 := by norm_num
    have hm_le : m ≤ 18 := (Nat.pow_dvd_pow_iff_le_right h3gt).mp hm_dvd
    have hKdvdS : Nat.card K_sub ∣ Nat.card S := Subgroup.card_dvd_of_le hKS
    rw [card_K_sub, hm] at hKdvdS
    have hm_ge : 18 ≤ m := (Nat.pow_dvd_pow_iff_le_right h3gt).mp hKdvdS
    rw [hm, le_antisymm hm_le hm_ge]
  exact (Subgroup.eq_of_le_of_card_ge hKS (by rw [hScard_eq, card_K_sub])).symm.le

lemma chiefFactor_G0 : OMA.S_mo_495690.IsChiefFactorIn G0 K_sub K_sub B_sub := by
  refine ⟨fun g hg => hg.1, le_rfl, K_sub_normal, B_sub_normal, ?_, ?_⟩
  · rw [lt_iff_le_and_ne]
    refine ⟨fun g hg => hg.1, ?_⟩
    intro heq
    have hmem : (⟨⟨1, 0, 0⟩, 0⟩ : G0) ∈ K_sub := rfl
    rw [← heq] at hmem
    have : (1 : F) = 0 := hmem.2
    exact one_ne_zero this
  · intro N hN hBN hNK
    by_cases hNB : N = B_sub
    · left; exact hNB
    · right
      have hB_lt : B_sub < N := lt_of_le_of_ne hBN (Ne.symm hNB)
      obtain ⟨n0, hn0N, hn0B⟩ := SetLike.exists_of_lt hB_lt
      have hn0t : n0.t = 0 := hNK hn0N
      have hn0x : n0.k.x ≠ 0 := fun hx => hn0B ⟨hn0t, hx⟩
      let W : Submodule (ZMod 3) F :=
        { carrier := {x : F | ∃ a b : F, (⟨⟨x, a, b⟩, 0⟩ : G0) ∈ N}
          zero_mem' := show ∃ a b : F, (⟨⟨0, a, b⟩, 0⟩ : G0) ∈ N from
            ⟨0, 0, show (⟨⟨0, 0, 0⟩, 0⟩ : G0) ∈ N from N.one_mem⟩
          add_mem' := fun {x₁ x₂} ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ => by
            refine ⟨a₁ + a₂ + x₁ * x₂ ^ 3, b₁ + b₂ + x₁ * a₂ ^ 3 + a₁ * x₂ ^ 9, ?_⟩
            have hmul := N.mul_mem h₁ h₂
            have heq : (⟨⟨x₁, a₁, b₁⟩, 0⟩ : G0) * ⟨⟨x₂, a₂, b₂⟩, 0⟩ =
                ⟨⟨x₁ + x₂, a₁ + a₂ + x₁ * x₂ ^ 3, b₁ + b₂ + x₁ * a₂ ^ 3 + a₁ * x₂ ^ 9⟩, 0⟩ := by
              apply G0.ext
              · apply K0.ext <;> simp [G0_mul_k, act_zero, K0_mul_x, K0_mul_a, K0_mul_b]
              · simp [G0_mul_t]
            rwa [heq] at hmul
          smul_mem' := fun c x ⟨a, b, hx⟩ => by
            change ∃ a' b' : F, (⟨⟨c • x, a', b'⟩, 0⟩ : G0) ∈ N
            fin_cases c
            · exact ⟨0, 0, by
                change (⟨⟨(0 : ZMod 3) • x, 0, 0⟩, 0⟩ : G0) ∈ N
                simpa using show (⟨⟨0, 0, 0⟩, 0⟩ : G0) ∈ N from N.one_mem⟩
            · exact ⟨a, b, by change (⟨⟨(1 : ZMod 3) • x, a, b⟩, 0⟩ : G0) ∈ N; simpa using hx⟩
            · refine ⟨a + a + x * x ^ 3, b + b + x * a ^ 3 + a * x ^ 9, ?_⟩
              change (⟨⟨(2 : ZMod 3) • x, a + a + x * x ^ 3, b + b + x * a ^ 3 + a * x ^ 9⟩, 0⟩ : G0) ∈ N
              have h2 : (2 : ZMod 3) = 1 + 1 := by decide
              rw [h2, add_smul, one_smul]
              have hmul := N.mul_mem hx hx
              have heq : (⟨⟨x, a, b⟩, 0⟩ : G0) * ⟨⟨x, a, b⟩, 0⟩ =
                  ⟨⟨x + x, a + a + x * x ^ 3, b + b + x * a ^ 3 + a * x ^ 9⟩, 0⟩ := by
                apply G0.ext
                · apply K0.ext <;> simp [G0_mul_k, act_zero, K0_mul_x, K0_mul_a, K0_mul_b]
                · simp [G0_mul_t]
              rwa [heq] at hmul }
      have hW_ne : W ≠ ⊥ := by
        intro hbot
        have hxmem : n0.k.x ∈ W := ⟨n0.k.a, n0.k.b, by
          have : (⟨⟨n0.k.x, n0.k.a, n0.k.b⟩, 0⟩ : G0) = n0 := G0.ext rfl hn0t.symm
          rwa [this]⟩
        rw [hbot] at hxmem
        exact hn0x hxmem
      have hW_mul : ∀ x ∈ W, lam * x ∈ W := by
        intro x ⟨a, b, hx⟩
        refine ⟨lam ^ 4 * a, lam ^ 13 * b, ?_⟩
        have hconj := hN.conj_mem _ hx ⟨1, 1⟩
        rw [conj_p1_k ⟨x, a, b⟩] at hconj
        have hv1 : (1 : ZMod 7).val = 1 := rfl
        simpa [act, hv1] using hconj
      have hW_top : W = ⊤ := zmod_subspace_eq_top_of_mul hW_ne adjoin_lam_eq_top hW_mul
      apply le_antisymm hNK
      intro g hgK
      have hgt : g.t = 0 := hgK
      have hgx : g.k.x ∈ W := hW_top ▸ Submodule.mem_top
      obtain ⟨a', b', hn'⟩ := hgx
      let n' : G0 := ⟨⟨g.k.x, a', b'⟩, 0⟩
      have hdiff : g * n'⁻¹ ∈ B_sub := by
        refine ⟨?_, ?_⟩
        · change (g * n'⁻¹).t = 0
          simp [G0_mul_t, G0_inv_t, hgt, n']
        · change (g * n'⁻¹).k.x = 0
          simp [G0_mul_k, G0_inv_k, hgt, act_zero, K0_mul_x, K0_inv_x, n']
      have hmul : (g * n'⁻¹) * n' ∈ N := N.mul_mem (hBN hdiff) hn'
      simpa using hmul

section ChiefRepAndC

noncomputable def quotMap : K_sub →* Multiplicative F where
  toFun g := Multiplicative.ofAdd g.1.k.x
  map_one' := rfl
  map_mul' g₁ g₂ := by
    have ht1 : g₁.1.t = 0 := g₁.2
    change Multiplicative.ofAdd (g₁.1 * g₂.1).k.x =
      Multiplicative.ofAdd g₁.1.k.x * Multiplicative.ofAdd g₂.1.k.x
    simp [G0_mul_k, ht1, act_zero, K0_mul_x, ofAdd_add]

noncomputable def chiefEquiv :
    Multiplicative F ≃* (K_sub ⧸ B_sub.subgroupOf K_sub) where
  toFun y := QuotientGroup.mk ⟨⟨⟨y.toAdd, 0, 0⟩, 0⟩, rfl⟩
  invFun := QuotientGroup.lift (B_sub.subgroupOf K_sub) quotMap (fun a ha => by
    have hx : (a : G0).k.x = 0 := ha.2
    change Multiplicative.ofAdd (a : G0).k.x = 1
    simp [hx])
  left_inv _ := rfl
  right_inv q := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    change QuotientGroup.mk ⟨⟨⟨a.1.k.x, 0, 0⟩, 0⟩, rfl⟩ = QuotientGroup.mk a
    apply QuotientGroup.eq.mpr
    refine ⟨?_, ?_⟩
    · have hat : a.1.t = 0 := a.2
      change (⟨⟨⟨a.1.k.x, 0, 0⟩, 0⟩, rfl⟩⁻¹ * a : K_sub).1.t = 0
      simp [Subgroup.coe_mul, Subgroup.coe_inv, G0_mul_t, G0_inv_t, hat]
    · change (⟨⟨⟨a.1.k.x, 0, 0⟩, 0⟩, rfl⟩⁻¹ * a : K_sub).1.k.x = 0
      simp [Subgroup.coe_mul, Subgroup.coe_inv, G0_mul_k, G0_inv_k, G0_inv_t, act_zero, K0_mul_x, K0_inv_x]
  map_mul' y₁ y₂ := by
    change QuotientGroup.mk ⟨⟨⟨(y₁ * y₂).toAdd, 0, 0⟩, 0⟩, rfl⟩ =
      QuotientGroup.mk (⟨⟨⟨y₁.toAdd, 0, 0⟩, 0⟩, rfl⟩ * ⟨⟨⟨y₂.toAdd, 0, 0⟩, 0⟩, rfl⟩ : K_sub)
    apply QuotientGroup.eq.mpr
    refine ⟨?_, ?_⟩
    · simp [G0_mul_t, G0_inv_t]
    · simp [G0_mul_k, G0_inv_k, G0_inv_t, act_zero, K0_mul_x, K0_inv_x]

lemma chiefEquiv_symm_mk (a : K_sub) :
    chiefEquiv.symm (QuotientGroup.mk a) = Multiplicative.ofAdd a.1.k.x := rfl

noncomputable def mulUnit (u : Fˣ) : (Module.End (ZMod 3) F)ˣ where
  val :=
    { toFun := fun v => (u : F) * v
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => by simp [Algebra.mul_smul_comm] }
  inv :=
    { toFun := fun v => ((u⁻¹ : Fˣ) : F) * v
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => by simp [Algebra.mul_smul_comm] }
  val_inv := by
    ext v
    simp [Module.End.mul_apply]
  inv_val := by
    ext v
    simp [Module.End.mul_apply]

noncomputable def mulUnitHom : Fˣ →* (Module.End (ZMod 3) F)ˣ where
  toFun := mulUnit
  map_one' := by ext v; simp [mulUnit]
  map_mul' u₁ u₂ := by ext v; simp [mulUnit, Module.End.mul_apply, mul_assoc]

noncomputable def rho : P_sub →* (Module.End (ZMod 3) F)ˣ where
  toFun p := mulUnit (lamUnit ^ p.1.t.val)
  map_one' := by
    ext v
    have h0 : (1 : P_sub).1.t.val = 0 := rfl
    change ((lamUnit ^ (1 : P_sub).1.t.val : Fˣ) : F) * v = v
    rw [h0, pow_zero, Units.val_one, one_mul]
  map_mul' p₁ p₂ := by
    ext v
    simp only [mulUnit, Units.val_mul, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hval : (p₁ * p₂).1.t = p₁.1.t + p₂.1.t := rfl
    rw [hval]
    have hl : ((lamUnit ^ (p₁.1.t + p₂.1.t).val : Fˣ) : F) =
        ((lamUnit ^ p₁.1.t.val : Fˣ) : F) * ((lamUnit ^ p₂.1.t.val : Fˣ) : F) := by
      simpa [lam] using lam_pow_zmod_add p₁.1.t p₂.1.t
    rw [hl, mul_assoc]

lemma isChiefFactorRep_G0 :
    OMA.S_mo_495690.IsChiefFactorRep P_sub K_sub B_sub 3 F rho chiefEquiv := by
  intro x v a hqa hx
  have hsymm := congrArg chiefEquiv.symm hqa
  rw [chiefEquiv_symm_mk] at hsymm
  have hav : a.1.k.x = v := by
    have := congrArg Multiplicative.toAdd hsymm
    simpa using this
  apply chiefEquiv.symm.injective
  rw [chiefEquiv_symm_mk, MulEquiv.symm_apply_apply]
  congr 1
  have hxk : x.1.k = 1 := x.2
  have hat : a.1.t = 0 := a.2
  have hcalc : (x.1 * a.1 * x.1⁻¹).k.x = lam ^ x.1.t.val * a.1.k.x := by
    have hk : (x.1 * a.1 * x.1⁻¹).k = act x.1.t a.1.k := by
      simp only [G0_mul_k, G0_mul_t, G0_inv_k, hxk, hat, add_zero, one_mul, ← act_add]
      have h0 : x.1.t + -x.1.t = 0 := add_neg_cancel x.1.t
      rw [h0, act_zero, inv_one, mul_one]
    rw [hk]
    rfl
  rw [hcalc, hav]
  rfl

lemma mulUnit_apply (u : Fˣ) (v : F) :
    ((mulUnit u).1 : Module.End (ZMod 3) F) v = (u : F) * v := rfl

lemma rho_apply (p : P_sub) (v : F) :
    ((rho p).1 : Module.End (ZMod 3) F) v = lam ^ p.1.t.val * v := by
  simp [rho, mulUnit, lam]

lemma mem_centralizer_rho_iff (f : (Module.End (ZMod 3) F)ˣ) :
    f ∈ Subgroup.centralizer (Set.range rho) ↔ ∃ u : Fˣ, mulUnit u = f := by
  constructor
  · intro hf
    rw [Subgroup.mem_centralizer_iff] at hf
    let p1 : P_sub := ⟨⟨1, 1⟩, rfl⟩
    have hcomm1 := hf (rho p1) (Set.mem_range_self p1)
    have hlam_comm : ∀ x : F, (f.1 : Module.End (ZMod 3) F) (lam * x) = lam * (f.1 : Module.End (ZMod 3) F) x := by
      intro x
      have hpt := congrArg (fun g : (Module.End (ZMod 3) F)ˣ => (g.1 : Module.End (ZMod 3) F) x) hcomm1
      rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply, rho_apply, rho_apply] at hpt
      have hv1 : p1.1.t.val = 1 := rfl
      rw [hv1, pow_one] at hpt
      exact hpt.symm
    have hmul_all := mul_closed_subalgebra_eq_top (f := (f.1 : Module.End (ZMod 3) F).toAddMonoidHom)
      adjoin_lam_eq_top hlam_comm
    have hf_eq : ∀ z : F, (f.1 : Module.End (ZMod 3) F) z = (f.1 : Module.End (ZMod 3) F) 1 * z := by
      intro z
      have hz := hmul_all z 1
      rw [mul_one, mul_comm] at hz
      exact hz
    have hf1_ne : (f.1 : Module.End (ZMod 3) F) 1 ≠ 0 := by
      intro h0
      have hzero : ∀ z : F, (f.1 : Module.End (ZMod 3) F) z = 0 := fun z => by rw [hf_eq z, h0, zero_mul]
      have hinv := congrArg (fun g : (Module.End (ZMod 3) F)ˣ => (g.1 : Module.End (ZMod 3) F) 1) (mul_inv_cancel f)
      simp only [Units.val_mul, Units.val_one, Module.End.mul_apply, Module.End.one_apply] at hinv
      rw [hzero] at hinv
      exact zero_ne_one hinv
    refine ⟨Units.mk0 ((f.1 : Module.End (ZMod 3) F) 1) hf1_ne, ?_⟩
    ext z
    simp [mulUnit, hf_eq z]
  · rintro ⟨u, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨p, rfl⟩
    ext x
    rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
      rho_apply, mulUnit_apply, mulUnit_apply, rho_apply]
    ring

noncomputable def centralizerEquivUnits :
    Fˣ ≃* Subgroup.centralizer (Set.range rho) where
  toFun u := ⟨mulUnit u, (mem_centralizer_rho_iff _).mpr ⟨u, rfl⟩⟩
  invFun g := Classical.choose ((mem_centralizer_rho_iff g.1).mp g.2)
  left_inv u := by
    have h := Classical.choose_spec ((mem_centralizer_rho_iff (mulUnit u)).mp ((mem_centralizer_rho_iff _).mpr ⟨u, rfl⟩))
    have h1 := congrArg (fun g : (Module.End (ZMod 3) F)ˣ => (g.1 : Module.End (ZMod 3) F) 1) h
    simp only [mulUnit, LinearMap.coe_mk, AddHom.coe_mk, mul_one] at h1
    exact Units.ext h1
  right_inv g := by
    apply Subtype.ext
    exact Classical.choose_spec ((mem_centralizer_rho_iff g.1).mp g.2)
  map_mul' u₁ u₂ := by
    apply Subtype.ext
    exact mulUnitHom.map_mul u₁ u₂

noncomputable def C0 : Subgroup Fˣ where
  carrier := {u : Fˣ | u ^ 91 = 1}
  mul_mem' {u₁ u₂} h₁ h₂ := by
    change (u₁ * u₂) ^ 91 = 1
    rw [mul_pow, h₁, h₂, one_mul]
  one_mem' := one_pow 91
  inv_mem' {u} hu := by
    change u⁻¹ ^ 91 = 1
    rw [inv_pow, hu, inv_one]

lemma card_C0 : Nat.card C0 = 91 := by
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_w : orderOf w = 728 := by
    rw [← card_F_units, ← Nat.card_eq_fintype_card (α := Fˣ)]
    exact orderOf_eq_card_of_forall_mem_zpowers hw
  have hC0_eq : C0 = Subgroup.zpowers (w ^ 8) := by
    ext u
    constructor
    · intro hu
      have hu91 : u ^ 91 = 1 := hu
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hw u)
      change w ^ k = u at hk
      have hk91 : w ^ (k * 91) = 1 := by
        rw [zpow_mul, hk]
        exact (zpow_natCast u 91).trans hu91
      have hdvd : (orderOf w : ℤ) ∣ k * 91 := orderOf_dvd_iff_zpow_eq_one.mpr hk91
      rw [hord_w] at hdvd
      have hdvd8 : (8 : ℤ) ∣ k := by omega
      obtain ⟨m, rfl⟩ := hdvd8
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      change (w ^ (8 : ℕ)) ^ m = u
      rw [← zpow_natCast w 8, ← zpow_mul, mul_comm ((8 : ℕ) : ℤ) m, ← hk]
      congr 1
      ring
    · intro hm
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hm
      change u ^ 91 = 1
      rw [← hm]
      change ((w ^ (8 : ℕ)) ^ m) ^ (91 : ℕ) = 1
      rw [← zpow_natCast, ← zpow_natCast w 8, ← zpow_mul, ← zpow_mul]
      have hord_z : (orderOf w : ℤ) = 728 := by exact_mod_cast hord_w
      have hw728 : w ^ (728 : ℤ) = 1 := by
        rw [← hord_z, zpow_natCast]
        exact pow_orderOf_eq_one w
      have hexp : ((8 : ℕ) : ℤ) * (m * ((91 : ℕ) : ℤ)) = (728 : ℤ) * m := by ring
      rw [hexp, zpow_mul, hw728, one_zpow]
  rw [hC0_eq, Nat.card_zpowers, orderOf_pow, hord_w]
  norm_num

noncomputable def C_sub : Subgroup (Subgroup.centralizer (Set.range rho)) :=
  Subgroup.map centralizerEquivUnits.toMonoidHom C0

lemma card_C_sub : Nat.card C_sub = 91 := by
  have heq : C0 ≃* C_sub := Subgroup.equivMapOfInjective C0 centralizerEquivUnits.toMonoidHom centralizerEquivUnits.injective
  rw [Nat.card_congr heq.toEquiv.symm, card_C0]

lemma index_C_sub : C_sub.index = 8 := by
  have hmul := Subgroup.card_mul_index C_sub
  rw [card_C_sub, Nat.card_congr centralizerEquivUnits.toEquiv.symm,
    Nat.card_eq_fintype_card (α := Fˣ), card_F_units] at hmul
  omega

lemma isCyclic_C_sub : IsCyclic C_sub := by
  have : IsCyclic Fˣ := inferInstance
  have : IsCyclic (Subgroup.centralizer (Set.range rho)) :=
    isCyclic_of_surjective centralizerEquivUnits.toMonoidHom centralizerEquivUnits.surjective
  exact Subgroup.isCyclic C_sub

lemma isHallPi_C_sub :
    OMA.S_mo_495690.IsHallPiSubgroup
      (OMA.S_mo_495690.IsPiPrime 7 3 (Module.finrank (ZMod 3) F)) C_sub := by
  rw [finrank_F]
  constructor
  · intro r hr hrcard
    rw [card_C_sub] at hrcard
    have hr713 : r ∣ 7 * 13 := hrcard
    rcases hr.dvd_mul.mp hr713 with hr7 | hr13
    · have hr_eq : r = 7 := ((Nat.dvd_prime (by norm_num)).mp hr7).resolve_left hr.ne_one
      subst hr_eq
      exact ⟨hr, by norm_num, by norm_num⟩
    · have hr_eq : r = 13 := ((Nat.dvd_prime (by norm_num)).mp hr13).resolve_left hr.ne_one
      subst hr_eq
      exact ⟨hr, by norm_num, by norm_num⟩
  · intro r hr hridx hpi
    rw [index_C_sub] at hridx
    have hr2 : r ∣ 2 ^ 3 := hridx
    have hr2' : r ∣ 2 := hr.dvd_of_dvd_pow hr2
    have hr_eq : r = 2 := ((Nat.dvd_prime (by norm_num)).mp hr2').resolve_left hr.ne_one
    subst hr_eq
    have : 7 ≤ 2 := hpi.2.2
    omega

end ChiefRepAndC

end GroupG0

section Contradiction

lemma exists_fpf_aut_of_embedding
    (G_hat : Type) [Group G_hat] [Fintype G_hat]
    (K_hat C_hat : Subgroup G_hat) (ι : G0 →* G_hat)
    (hι_inj : Function.Injective ι)
    (hFrob : OMA.S_mo_495690.IsFrobeniusGroupWith G_hat K_hat C_hat)
    (hK_map : Subgroup.map ι K_sub = K_hat)
    (eC : C_hat ≃* C_sub) :
    ∃ α : K0 ≃* K0,
      (∀ u : K0, (α^[13]) u = u) ∧
      (∀ u : K0, α u = u → u = 1) ∧
      (∀ u : K0, α (act 1 u) = act 1 (α u)) := by
  have hK_norm : K_hat.Normal := hFrob.1
  have hdisj : Disjoint K_hat C_hat := hFrob.2.2.2.1
  have hsup : K_hat ⊔ C_hat = ⊤ := hFrob.2.2.2.2.1
  have hfrob_conj := hFrob.2.2.2.2.2
  have hdisj_bot : K_hat ⊓ C_hat = ⊥ := disjoint_iff.mp hdisj
  have hK_hat_card : Nat.card K_hat = 3 ^ 18 := by
    have heq := (K_sub.equivMapOfInjective ι hι_inj).trans (MulEquiv.subgroupCongr hK_map)
    rw [← Nat.card_congr heq.toEquiv, card_K_sub]
  have hC_hat_card : Nat.card C_hat = 91 := by
    rw [Nat.card_congr eC.toEquiv, card_C_sub]
  have exists_mul_kc : ∀ g : G_hat, ∃ k ∈ K_hat, ∃ c ∈ C_hat, g = k * c := by
    let M : Subgroup G_hat :=
      { carrier := {g : G_hat | ∃ k ∈ K_hat, ∃ c ∈ C_hat, g = k * c}
        mul_mem' := by
          rintro _ _ ⟨k₁, hk₁, c₁, hc₁, rfl⟩ ⟨k₂, hk₂, c₂, hc₂, rfl⟩
          refine ⟨k₁ * (c₁ * k₂ * c₁⁻¹), K_hat.mul_mem hk₁ (hK_norm.conj_mem _ hk₂ c₁),
            c₁ * c₂, C_hat.mul_mem hc₁ hc₂, ?_⟩
          group
        one_mem' := ⟨1, K_hat.one_mem, 1, C_hat.one_mem, (mul_one 1).symm⟩
        inv_mem' := by
          rintro _ ⟨k, hk, c, hc, rfl⟩
          refine ⟨c⁻¹ * k⁻¹ * c, by simpa only [inv_inv] using hK_norm.conj_mem _ (K_hat.inv_mem hk) c⁻¹,
            c⁻¹, C_hat.inv_mem hc, ?_⟩
          group }
    have hKM : K_hat ≤ M := fun k hk => ⟨k, hk, 1, C_hat.one_mem, (mul_one k).symm⟩
    have hCM : C_hat ≤ M := fun c hc => ⟨1, K_hat.one_mem, c, hc, (one_mul c).symm⟩
    have htopM : M = ⊤ := eq_top_iff.mpr (hsup ▸ sup_le hKM hCM)
    intro g
    change g ∈ M
    rw [htopM]
    exact Subgroup.mem_top g
  have exists_mul_ck : ∀ g : G_hat, ∃ c ∈ C_hat, ∃ k ∈ K_hat, g = c * k := by
    intro g
    obtain ⟨k', hk', c, hc, rfl⟩ := exists_mul_kc g
    refine ⟨c, hc, c⁻¹ * k' * c, by simpa only [inv_inv] using hK_norm.conj_mem _ hk' c⁻¹, ?_⟩
    group
  have hG_hat_card : Nat.card G_hat = 3 ^ 18 * 91 := by
    let f : K_hat × C_hat → G_hat := fun p => p.1.1 * p.2.1
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨k₁, hk₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨c₂, hc₂⟩⟩ h
        dsimp [f] at h
        have hkc : k₂⁻¹ * k₁ = c₂ * c₁⁻¹ := by
          calc k₂⁻¹ * k₁ = k₂⁻¹ * (k₁ * c₁) * c₁⁻¹ := by group
            _ = k₂⁻¹ * (k₂ * c₂) * c₁⁻¹ := by rw [h]
            _ = c₂ * c₁⁻¹ := by group
        have hKmem : k₂⁻¹ * k₁ ∈ K_hat := K_hat.mul_mem (K_hat.inv_mem hk₂) hk₁
        have hCmem : k₂⁻¹ * k₁ ∈ C_hat := hkc ▸ C_hat.mul_mem hc₂ (C_hat.inv_mem hc₁)
        have hbot : k₂⁻¹ * k₁ = 1 := Subgroup.mem_bot.mp (hdisj_bot ▸ Subgroup.mem_inf.mpr ⟨hKmem, hCmem⟩)
        have hk_eq : k₁ = k₂ := by
          have := congrArg (k₂ * ·) hbot
          simpa [mul_assoc] using this
        have hc_eq : c₁ = c₂ := by
          rw [hk_eq] at h
          exact mul_left_cancel h
        ext <;> [exact hk_eq; exact hc_eq]
      · intro g
        obtain ⟨k, hk, c, hc, rfl⟩ := exists_mul_kc g
        exact ⟨⟨⟨k, hk⟩, ⟨c, hc⟩⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, hK_hat_card, hC_hat_card]
  let P_hat : Subgroup G_hat := Subgroup.map ι P_sub
  have hP_hat_card : Nat.card P_hat = 7 := by
    rw [← Nat.card_congr (P_sub.equivMapOfInjective ι hι_inj).toEquiv, card_P_sub]
  letI : Fintype C_hat := Fintype.ofFinite C_hat
  have hy7 : ∃ y7 : C_hat, orderOf y7 = 7 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact exists_prime_orderOf_dvd_card 7 (by rw [← Nat.card_eq_fintype_card (α := C_hat), hC_hat_card]; norm_num)
  obtain ⟨y7, hy7_ord⟩ := hy7
  let H7 : Subgroup G_hat := Subgroup.zpowers (y7 : G_hat)
  have hH7_le : H7 ≤ C_hat := Subgroup.zpowers_le.mpr y7.2
  have hH7_card : Nat.card H7 = 7 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hy7_ord]
  have h_conj_sub : ∃ g : G_hat, ∀ x ∈ P_hat, g * x * g⁻¹ ∈ H7 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have h7gt : 1 < 7 := by norm_num
    have hP_pg : IsPGroup 7 P_hat := IsPGroup.iff_card.mpr ⟨1, by rw [hP_hat_card]; ring⟩
    have hH_pg : IsPGroup 7 H7 := IsPGroup.iff_card.mpr ⟨1, by rw [hH7_card]; ring⟩
    obtain ⟨S1, hS1⟩ := hP_pg.exists_le_sylow
    obtain ⟨S2, hS2⟩ := hH_pg.exists_le_sylow
    have hS1_eq : (S1 : Subgroup G_hat) = P_hat := by
      have hdvdG : Nat.card S1 ∣ Nat.card G_hat := Subgroup.card_subgroup_dvd_card (S1 : Subgroup G_hat)
      rw [hG_hat_card] at hdvdG
      obtain ⟨m, hm⟩ := S1.2.exists_card_eq
      have hcop : Nat.Coprime (7 ^ m) (3 ^ 18 * 13) := Nat.Coprime.pow_left m (by norm_num)
      have hm7 : 7 ^ m ∣ 7 := hcop.dvd_of_dvd_mul_right (by rw [← hm]; convert hdvdG using 1; ring)
      have hm_le : m ≤ 1 := (Nat.pow_dvd_pow_iff_le_right h7gt).mp (by simpa only [pow_one] using hm7)
      have hPdvd : 7 ^ 1 ∣ 7 ^ m := by
        rw [pow_one, ← hm]
        conv_lhs => rw [← hP_hat_card]
        exact Subgroup.card_dvd_of_le hS1
      have hm_ge : 1 ≤ m := (Nat.pow_dvd_pow_iff_le_right h7gt).mp hPdvd
      have hcard : Nat.card S1 = 7 := by rw [hm, le_antisymm hm_le hm_ge, pow_one]
      exact (Subgroup.eq_of_le_of_card_ge hS1 (by rw [hcard, hP_hat_card])).symm
    have hS2_eq : (S2 : Subgroup G_hat) = H7 := by
      have hdvdG : Nat.card S2 ∣ Nat.card G_hat := Subgroup.card_subgroup_dvd_card (S2 : Subgroup G_hat)
      rw [hG_hat_card] at hdvdG
      obtain ⟨m, hm⟩ := S2.2.exists_card_eq
      have hcop : Nat.Coprime (7 ^ m) (3 ^ 18 * 13) := Nat.Coprime.pow_left m (by norm_num)
      have hm7 : 7 ^ m ∣ 7 := hcop.dvd_of_dvd_mul_right (by rw [← hm]; convert hdvdG using 1; ring)
      have hm_le : m ≤ 1 := (Nat.pow_dvd_pow_iff_le_right h7gt).mp (by simpa only [pow_one] using hm7)
      have hHdvd : 7 ^ 1 ∣ 7 ^ m := by
        rw [pow_one, ← hm]
        conv_lhs => rw [← hH7_card]
        exact Subgroup.card_dvd_of_le hS2
      have hm_ge : 1 ≤ m := (Nat.pow_dvd_pow_iff_le_right h7gt).mp hHdvd
      have hcard : Nat.card S2 = 7 := by rw [hm, le_antisymm hm_le hm_ge, pow_one]
      exact (Subgroup.eq_of_le_of_card_ge hS2 (by rw [hcard, hH7_card])).symm
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G_hat S1 S2
    refine ⟨g, fun x hx => ?_⟩
    have hx1 : x ∈ (S1 : Subgroup G_hat) := hS1_eq ▸ hx
    have hx_set : x ∈ ((S1 : Sylow 7 G_hat) : Set G_hat) := hx1
    have hmem : g * x * g⁻¹ ∈ ((g • S1 : Sylow 7 G_hat) : Set G_hat) := by
      rw [Sylow.coe_smul, Set.mem_smul_set]
      exact ⟨x, hx_set, by simp⟩
    rw [hg] at hmem
    change g * x * g⁻¹ ∈ (S2 : Subgroup G_hat) at hmem
    rwa [hS2_eq] at hmem
  obtain ⟨g_conj, hg_conj⟩ := h_conj_sub
  obtain ⟨c_conj, hc_conj, k_conj, hk_conj, rfl⟩ := exists_mul_ck g_conj
  let ι' : G0 →* G_hat := (MulAut.conj k_conj).toMonoidHom.comp ι
  have hι'_inj : Function.Injective ι' := (MulAut.conj k_conj).injective.comp hι_inj
  have hK'_map : Subgroup.map ι' K_sub = K_hat := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hιa : ι a ∈ K_hat := hK_map ▸ Subgroup.mem_map_of_mem ι ha
      exact hK_norm.conj_mem _ hιa k_conj
    · intro hx
      have hconj_in : k_conj⁻¹ * x * k_conj ∈ K_hat := by
        simpa only [inv_inv] using hK_norm.conj_mem _ hx k_conj⁻¹
      rw [← hK_map] at hconj_in
      obtain ⟨a, ha, ha_eq⟩ := hconj_in
      refine ⟨a, ha, ?_⟩
      change k_conj * ι a * k_conj⁻¹ = x
      rw [ha_eq]
      group
  have hP'_in_C : ∀ x ∈ P_sub, ι' x ∈ C_hat := by
    intro x hx
    have hxP : ι x ∈ P_hat := Subgroup.mem_map_of_mem ι hx
    have hconj_H7 := hg_conj (ι x) hxP
    have hconj_C : (c_conj * k_conj) * ι x * (c_conj * k_conj)⁻¹ ∈ C_hat := hH7_le hconj_H7
    have hre : ι' x = c_conj⁻¹ * ((c_conj * k_conj) * ι x * (c_conj * k_conj)⁻¹) * c_conj := by
      change k_conj * ι x * k_conj⁻¹ = _
      group
    rw [hre]
    exact C_hat.mul_mem (C_hat.mul_mem (C_hat.inv_mem hc_conj) hconj_C) hc_conj
  have hσ : ∃ σ : C_hat, orderOf σ = 13 := by
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact exists_prime_orderOf_dvd_card 13 (by rw [← Nat.card_eq_fintype_card (α := C_hat), hC_hat_card]; norm_num)
  obtain ⟨σ, hσ_ord⟩ := hσ
  let φ : K0 ≃* K_hat :=
    K_equiv_K0.symm.trans ((K_sub.equivMapOfInjective ι' hι'_inj).trans (MulEquiv.subgroupCongr hK'_map))
  have φ_coe : ∀ u : K0, (φ u).1 = ι' ⟨u, 0⟩ := fun _ => rfl
  let α : K0 ≃* K0 :=
    { toFun := fun u => φ.symm ⟨σ.1 * (φ u).1 * σ.1⁻¹, hK_norm.conj_mem _ (φ u).2 σ.1⟩
      invFun := fun u => φ.symm ⟨σ.1⁻¹ * (φ u).1 * σ.1, by simpa only [inv_inv] using hK_norm.conj_mem _ (φ u).2 σ.1⁻¹⟩
      left_inv := fun u => by
        apply φ.injective
        rw [φ.apply_symm_apply]
        apply Subtype.ext
        have h1 : (φ (φ.symm ⟨σ.1 * (φ u).1 * σ.1⁻¹, hK_norm.conj_mem _ (φ u).2 σ.1⟩)).1 =
            σ.1 * (φ u).1 * σ.1⁻¹ :=
          congrArg Subtype.val (φ.apply_symm_apply _)
        simp only at *
        rw [h1]
        group
      right_inv := fun u => by
        apply φ.injective
        rw [φ.apply_symm_apply]
        apply Subtype.ext
        have h1 : (φ (φ.symm ⟨σ.1⁻¹ * (φ u).1 * σ.1, by simpa only [inv_inv] using hK_norm.conj_mem _ (φ u).2 σ.1⁻¹⟩)).1 =
            σ.1⁻¹ * (φ u).1 * σ.1 :=
          congrArg Subtype.val (φ.apply_symm_apply _)
        simp only at *
        rw [h1]
        group
      map_mul' := fun u v => by
        rw [← map_mul φ.symm]
        congr 1
        apply Subtype.ext
        simp only [Subgroup.coe_mul, φ.map_mul]
        group }
  have α_coe : ∀ u : K0, (φ (α u)).1 = σ.1 * (φ u).1 * σ.1⁻¹ := fun u =>
    congrArg Subtype.val (φ.apply_symm_apply ⟨σ.1 * (φ u).1 * σ.1⁻¹, hK_norm.conj_mem _ (φ u).2 σ.1⟩)
  have α_iter_coe : ∀ (n : ℕ) (u : K0), (φ ((α^[n]) u)).1 = σ.1 ^ n * (φ u).1 * (σ.1 ^ n)⁻¹ := by
    intro n u
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', α_coe, ih, pow_succ']
      group
  refine ⟨α, ?_, ?_, ?_⟩
  · intro u
    apply φ.injective
    apply Subtype.ext
    rw [α_iter_coe 13 u]
    have hσ13 : σ.1 ^ 13 = 1 := by
      have : σ ^ 13 = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
      simpa using congrArg Subtype.val this
    rw [hσ13, one_mul, inv_one, mul_one]
  · intro u hu
    by_contra hu1
    have hφ1 : (φ u).1 ≠ 1 := by
      intro h
      apply hu1
      apply φ.injective
      apply Subtype.ext
      simpa using h
    have hnotC : (φ u).1 ∉ C_hat := by
      intro hc
      exact hφ1 (Subgroup.mem_bot.mp (hdisj_bot ▸ Subgroup.mem_inf.mpr ⟨(φ u).2, hc⟩))
    have hα : σ.1 * (φ u).1 * σ.1⁻¹ = (φ u).1 := by
      have h := congrArg (fun x => (φ x).1) hu
      rwa [α_coe] at h
    have hcomm : σ.1 * (φ u).1 = (φ u).1 * σ.1 := by
      calc σ.1 * (φ u).1 = (σ.1 * (φ u).1 * σ.1⁻¹) * σ.1 := by group
        _ = (φ u).1 * σ.1 := by rw [hα]
    have hfix : (φ u).1 * σ.1 * (φ u).1⁻¹ = σ.1 := by
      rw [← hcomm]
      group
    have hσ1 : σ.1 = 1 := hfrob_conj (φ u).1 hnotC σ.1 σ.2 (by rw [hfix]; exact σ.2)
    have hσ_eq1 : σ = 1 := Subtype.ext hσ1
    rw [hσ_eq1, orderOf_one] at hσ_ord
    omega
  · intro u
    letI : IsCyclic C_sub := isCyclic_C_sub
    have : IsCyclic C_hat := isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
    let p1 : G0 := ⟨1, 1⟩
    have hp1P : p1 ∈ P_sub := rfl
    let c1 : C_hat := ⟨ι' p1, hP'_in_C p1 hp1P⟩
    have hcomm : c1 * σ = σ * c1 := by
      obtain ⟨g_gen, hg_gen⟩ := IsCyclic.exists_generator (α := C_hat)
      obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen c1)
      obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen σ)
      change g_gen ^ k₁ = c1 at hk₁
      change g_gen ^ k₂ = σ at hk₂
      rw [← hk₁, ← hk₂, ← zpow_add, add_comm k₁ k₂, zpow_add]
    have hcomm_val : c1.1 * σ.1 = σ.1 * c1.1 := congrArg Subtype.val hcomm
    have hconj_act : ∀ v : K0, c1.1 * (φ v).1 * c1.1⁻¹ = (φ (act 1 v)).1 := by
      intro v
      rw [φ_coe, φ_coe]
      change ι' p1 * ι' ⟨v, 0⟩ * (ι' p1)⁻¹ = ι' ⟨act 1 v, 0⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      exact conj_p1_k v
    apply φ.injective
    apply Subtype.ext
    rw [α_coe, ← hconj_act u, ← hconj_act (α u), α_coe]
    calc σ.1 * (c1.1 * (φ u).1 * c1.1⁻¹) * σ.1⁻¹
        = (σ.1 * c1.1) * (φ u).1 * (σ.1 * c1.1)⁻¹ := by group
      _ = (c1.1 * σ.1) * (φ u).1 * (c1.1 * σ.1)⁻¹ := by rw [hcomm_val]
      _ = c1.1 * (σ.1 * (φ u).1 * σ.1⁻¹) * c1.1⁻¹ := by group

lemma no_fpf_aut_commuting_act1 (α : K0 ≃* K0)
    (α_iter_13 : ∀ u : K0, (α^[13]) u = u)
    (α_fpf : ∀ u : K0, α u = u → u = 1)
    (α_act1 : ∀ u : K0, α (act 1 u) = act 1 (α u)) : False := by
  have α_mem_B0 : ∀ {u : K0}, u ∈ B0 → α u ∈ B0 := by
    intro u hu
    rw [← C_comm_eq_B0] at hu ⊢
    have hle : C_comm ≤ C_comm.comap α.toMonoidHom := by
      unfold C_comm
      rw [Subgroup.closure_le]
      rintro _ ⟨g, h, rfl⟩
      change α (g * h * g⁻¹ * h⁻¹) ∈ C_comm
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      exact Subgroup.subset_closure ⟨α g, α h, rfl⟩
    exact hle hu
  have α_mem_center : ∀ {u : K0}, u ∈ Subgroup.center K0 → α u ∈ Subgroup.center K0 := by
    intro u hu
    rw [Subgroup.mem_center_iff] at hu ⊢
    intro v
    calc v * α u = α (α.symm v * u) := by simp
      _ = α (u * α.symm v) := by rw [hu (α.symm v)]
      _ = α u * v := by simp
  let α1_fun : F → F := fun x => (α ⟨x, 0, 0⟩).x
  have α_x_eq : ∀ u : K0, (α u).x = α1_fun u.x := by
    intro u
    have hdiff : u * (⟨u.x, 0, 0⟩ : K0)⁻¹ ∈ B0 := by
      change (u * (⟨u.x, 0, 0⟩ : K0)⁻¹).x = 0
      simp [K0_mul_x, K0_inv_x]
    have hαdiff := α_mem_B0 hdiff
    change (α (u * (⟨u.x, 0, 0⟩ : K0)⁻¹)).x = 0 at hαdiff
    rw [map_mul, map_inv, K0_mul_x, K0_inv_x, ← sub_eq_add_neg] at hαdiff
    exact sub_eq_zero.mp hαdiff
  let α1Hom : F →+ F :=
    { toFun := α1_fun
      map_zero' := by
        change (α (1 : K0)).x = 0
        rw [map_one, K0_one_x]
      map_add' := fun x y => by
        have hsum : (⟨x + y, 0, 0⟩ : K0).x = (⟨x, 0, 0⟩ * ⟨y, 0, 0⟩ : K0).x := by
          simp [K0_mul_x]
        have h1 : (α ⟨x + y, 0, 0⟩).x = α1_fun (x + y) := rfl
        have h2 : (α (⟨x, 0, 0⟩ * ⟨y, 0, 0⟩)).x = α1_fun (x + y) := by
          rw [α_x_eq, K0_mul_x]
        have h3 : (α (⟨x, 0, 0⟩ * ⟨y, 0, 0⟩)).x = α1_fun x + α1_fun y := by
          rw [map_mul, K0_mul_x]
        exact h2.symm.trans h3 }
  have α1_mul_lam : ∀ x : F, α1Hom (lam * x) = lam * α1Hom x := by
    intro x
    have hv1 : (1 : ZMod 7).val = 1 := rfl
    have hact : (⟨lam * x, 0, 0⟩ : K0) = act 1 ⟨x, 0, 0⟩ := by
      apply K0.ext <;> simp [act, hv1]
    change (α ⟨lam * x, 0, 0⟩).x = lam * (α ⟨x, 0, 0⟩).x
    rw [hact, α_act1]
    simp [act, hv1]
  let ξ : F := α1Hom 1
  have α1_eq : ∀ x : F, α1Hom x = ξ * x := by
    intro x
    have h := mul_closed_subalgebra_eq_top adjoin_lam_eq_top α1_mul_lam x 1
    simpa [ξ, mul_comm] using h
  have α_iter_x : ∀ (n : ℕ) (u : K0), (α^[n] u).x = ξ ^ n * u.x := by
    intro n u
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', α_x_eq, show α1_fun = α1Hom from rfl, α1_eq, ih, pow_succ']
      ring
  have hξ13 : ξ ^ 13 = 1 := by
    have h := α_iter_x 13 ⟨1, 0, 0⟩
    rw [α_iter_13] at h
    simpa using h.symm
  have hξ_ne1 : ξ ≠ 1 := by
    intro hξ1
    have α_iter_x_one : ∀ (n : ℕ) {u : K0}, u.x = 1 → (α^[n] u).x = 1 := by
      intro n u hu
      rw [α_iter_x, hξ1, one_pow, one_mul, hu]
    let S1 := {u : K0 // u.x = 1}
    let eS1 : S1 ≃ F × F :=
      { toFun := fun u => (u.1.a, u.1.b)
        invFun := fun p => ⟨⟨1, p.1, p.2⟩, rfl⟩
        left_inv := fun u => Subtype.ext (by apply K0.ext; exact u.2.symm; rfl; rfl)
        right_inv := fun _ => rfl }
    letI : Fintype S1 := Fintype.ofEquiv (F × F) eS1.symm
    have hcardS1 : Fintype.card S1 = 3 ^ 12 := by
      rw [Fintype.card_congr eS1, Fintype.card_prod, card_F]
      norm_num
    have α_iter_mod13 : ∀ (m : ℕ) (u : K0), (α^[m]) u = (α^[m % 13]) u := by
      intro m u
      have hdiv : ∀ k r : ℕ, (α^[13 * k + r]) u = (α^[r]) u := by
        intro k r
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 13 * (k + 1) + r = 13 + (13 * k + r) by ring,
            Function.iterate_add_apply, ih, α_iter_13]
      conv_lhs => rw [← Nat.div_add_mod m 13]
      exact hdiv (m / 13) (m % 13)
    letI : MulAction (Multiplicative (ZMod 13)) S1 :=
      { smul := fun g u => ⟨(α^[g.toAdd.val]) u.1, α_iter_x_one _ u.2⟩
        one_smul := fun u => Subtype.ext (by
          change (α^[(0 : ZMod 13).val]) u.1 = u.1
          have hv0 : (0 : ZMod 13).val = 0 := rfl
          rw [hv0, Function.iterate_zero, id_eq])
        mul_smul := fun g₁ g₂ u => by
          apply Subtype.ext
          change (α^[(g₁.toAdd + g₂.toAdd).val]) u.1 = (α^[g₁.toAdd.val]) ((α^[g₂.toAdd.val]) u.1)
          rw [← Function.iterate_add_apply, α_iter_mod13 (g₁.toAdd + g₂.toAdd).val,
            α_iter_mod13 (g₁.toAdd.val + g₂.toAdd.val)]
          simp [ZMod.val_add] }
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have hG13 : IsPGroup 13 (Multiplicative (ZMod 13)) :=
      IsPGroup.iff_card.mpr ⟨1, by simp [Nat.card_eq_fintype_card, ZMod.card]⟩
    letI : Fintype (MulAction.fixedPoints (Multiplicative (ZMod 13)) S1) := Fintype.ofFinite _
    have hmodeq := hG13.card_modEq_card_fixedPoints S1
    rw [Nat.card_eq_fintype_card, hcardS1, Nat.card_eq_fintype_card] at hmodeq
    have hpos : 0 < Fintype.card (MulAction.fixedPoints (Multiplicative (ZMod 13)) S1) := by
      by_contra h0
      have hzero : Fintype.card (MulAction.fixedPoints (Multiplicative (ZMod 13)) S1) = 0 := by omega
      rw [hzero] at hmodeq
      norm_num [Nat.ModEq] at hmodeq
    obtain ⟨u_fix, hu_fix⟩ := Fintype.card_pos_iff.mp hpos
    have hsm1 := hu_fix (Multiplicative.ofAdd (1 : ZMod 13))
    have hαu : α u_fix.1 = u_fix.1 := by
      have h1 : (Multiplicative.ofAdd (1 : ZMod 13) • u_fix).1 = u_fix.1 :=
        congrArg Subtype.val hsm1
      change (α^[((1 : ZMod 13).val)]) u_fix.1 = u_fix.1 at h1
      have hv1 : (1 : ZMod 13).val = 1 := rfl
      rwa [hv1, Function.iterate_one] at h1
    have hu1 := α_fpf u_fix.1 hαu
    have hx0 : u_fix.1.x = 0 := congrArg K0.x hu1
    have hx1 : u_fix.1.x = 1 := u_fix.2
    exact one_ne_zero (hx1.symm.trans hx0)
  let α2_fun : F → F := fun a => (α ⟨0, a, 0⟩).a
  have α_a_eq : ∀ {u : K0}, u.x = 0 → (α u).a = α2_fun u.a := by
    intro u hux
    have hdiff : u * (⟨0, u.a, 0⟩ : K0)⁻¹ ∈ Subgroup.center K0 := by
      rw [mem_center_K0_iff]
      simp [K0_mul_x, K0_mul_a, K0_inv_x, K0_inv_a, hux]
    have hαdiff := α_mem_center hdiff
    rw [mem_center_K0_iff, map_mul, map_inv] at hαdiff
    have hx1 : (α u).x = 0 := α_mem_B0 hux
    have hx2 : (α ⟨0, u.a, 0⟩).x = 0 := α_mem_B0 rfl
    have ha := hαdiff.2
    rw [K0_mul_a, K0_inv_x, K0_inv_a, hx1, hx2] at ha
    linear_combination ha
  let α2Hom : F →+ F :=
    { toFun := α2_fun
      map_zero' := by
        change (α (1 : K0)).a = 0
        rw [map_one, K0_one_a]
      map_add' := fun a₁ a₂ => by
        have heq : (⟨0, a₁ + a₂, 0⟩ : K0) = ⟨0, a₁, 0⟩ * ⟨0, a₂, 0⟩ := by
          apply K0.ext <;> simp [K0_mul_x, K0_mul_a, K0_mul_b]
        change (α ⟨0, a₁ + a₂, 0⟩).a = (α ⟨0, a₁, 0⟩).a + (α ⟨0, a₂, 0⟩).a
        rw [heq, map_mul, K0_mul_a]
        have hx1 : (α ⟨0, a₁, 0⟩).x = 0 := α_mem_B0 rfl
        have hx2 : (α ⟨0, a₂, 0⟩).x = 0 := α_mem_B0 rfl
        rw [hx1, hx2]
        ring }
  have α2_mul_lam4 : ∀ a : F, α2Hom (lam ^ 4 * a) = lam ^ 4 * α2Hom a := by
    intro a
    have hv1 : (1 : ZMod 7).val = 1 := rfl
    have hact : (⟨0, lam ^ 4 * a, 0⟩ : K0) = act 1 ⟨0, a, 0⟩ := by
      apply K0.ext <;> simp [act, hv1]
    change (α ⟨0, lam ^ 4 * a, 0⟩).a = lam ^ 4 * (α ⟨0, a, 0⟩).a
    rw [hact, α_act1]
    simp [act, hv1]
  let c2 : F := α2Hom 1
  have α2_eq : ∀ a : F, α2Hom a = c2 * a := by
    intro a
    have h := mul_closed_subalgebra_eq_top adjoin_lam4_eq_top α2_mul_lam4 a 1
    simpa [c2, mul_comm] using h
  have hc2_eq : c2 = ξ ^ 4 := by
    let g1 : K0 := ⟨1, 0, 0⟩
    let g2 : K0 := ⟨lam, 0, 0⟩
    let comm12 : K0 := g1 * g2 * g1⁻¹ * g2⁻¹
    have hcx : comm12.x = 0 := K0_comm_x g1 g2
    have hca : comm12.a = lam ^ 3 - lam := by
      rw [K0_comm_a]
      simp [g1, g2]
    have hway1 : (α comm12).a = c2 * (lam ^ 3 - lam) := by
      rw [α_a_eq hcx, hca]
      exact α2_eq _
    have hway2 : (α comm12).a = ξ ^ 4 * (lam ^ 3 - lam) := by
      have hαcomm : α comm12 = (α g1) * (α g2) * (α g1)⁻¹ * (α g2)⁻¹ := by
        simp [comm12]
      rw [hαcomm, K0_comm_a]
      have hx1 : (α g1).x = ξ := by
        rw [α_x_eq, show α1_fun = α1Hom from rfl, α1_eq]
        change ξ * (1 : F) = ξ
        ring
      have hx2 : (α g2).x = ξ * lam := by
        rw [α_x_eq, show α1_fun = α1Hom from rfl, α1_eq]
      rw [hx1, hx2]
      ring
    have hdiff : (c2 - ξ ^ 4) * (lam ^ 3 - lam) = 0 := by linear_combination hway1.symm.trans hway2
    rcases mul_eq_zero.mp hdiff with h0 | hlam0
    · exact sub_eq_zero.mp h0
    · exact False.elim (lam_three_ne_lam (sub_eq_zero.mp hlam0))
  have α2_eq' : ∀ a : F, α2Hom a = ξ ^ 4 * a := fun a => by rw [α2_eq a, hc2_eq]
  let u0 : K0 := ⟨0, lam, 0⟩
  let v0 : K0 := ⟨1, 0, 0⟩
  let z0 : K0 := u0 * v0 * u0⁻¹ * v0⁻¹
  have hz0_eq : z0 = ⟨0, 0, lam - lam ^ 3⟩ := by
    have := K0_comm_of_x_eq_zero (u := u0) (v := v0) rfl
    simpa [z0, u0, v0] using this
  have hz0_ne : z0 ≠ 1 := by
    intro h1
    rw [hz0_eq] at h1
    have hb := congrArg K0.b h1
    simp [K0_one_b] at hb
    exact lam_three_ne_lam (by linear_combination -hb)
  have hαz0 : α z0 = z0 := by
    have hαcomm : α z0 = (α u0) * (α v0) * (α u0)⁻¹ * (α v0)⁻¹ := by simp [z0]
    have hu0x : (α u0).x = 0 := α_mem_B0 rfl
    have hu0a : (α u0).a = ξ ^ 4 * lam := by
      rw [α_a_eq rfl]
      exact α2_eq' lam
    have hv0x : (α v0).x = ξ := by
      rw [α_x_eq, show α1_fun = α1Hom from rfl, α1_eq]
      simp [v0]
    rw [hαcomm, K0_comm_of_x_eq_zero hu0x, hu0a, hv0x, hz0_eq]
    apply K0.ext <;> simp
    have hterm : (ξ ^ 4 * lam) * ξ ^ 9 - ξ * (ξ ^ 4 * lam) ^ 3 = ξ ^ 13 * (lam - lam ^ 3) := by ring
    rw [hterm, hξ13, one_mul]
  exact hz0_ne (α_fpf z0 hαz0)

lemma contradiction_of_embedding
    (G_hat : Type) [Group G_hat] [Fintype G_hat]
    (K_hat C_hat : Subgroup G_hat) (ι : G0 →* G_hat)
    (hι_inj : Function.Injective ι)
    (hFrob : OMA.S_mo_495690.IsFrobeniusGroupWith G_hat K_hat C_hat)
    (hK_map : Subgroup.map ι K_sub = K_hat)
    (eC : C_hat ≃* C_sub) : False := by
  obtain ⟨α, h13, hfpf, hact1⟩ :=
    exists_fpf_aut_of_embedding G_hat K_hat C_hat ι hι_inj hFrob hK_map eC
  exact no_fpf_aut_commuting_act1 α h13 hfpf hact1

end Contradiction

end OMA.Mo495690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495690.main) := by
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨G_hat, _, _, K_hat, C_hat, ι, hι_inj, hFrob, hK_map, ⟨eC⟩⟩ :=
    hmain 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      OMA.Mo495690.G0 OMA.Mo495690.K_sub OMA.Mo495690.P_sub
      OMA.Mo495690.frobenius_G0 OMA.Mo495690.sylow_K_sub
      OMA.Mo495690.isCyclic_P_sub OMA.Mo495690.card_P_sub
      OMA.Mo495690.K_sub OMA.Mo495690.B_sub OMA.Mo495690.chiefFactor_G0
      OMA.Mo495690.F OMA.Mo495690.rho OMA.Mo495690.chiefEquiv
      OMA.Mo495690.isChiefFactorRep_G0
      OMA.Mo495690.C_sub OMA.Mo495690.isHallPi_C_sub OMA.Mo495690.isCyclic_C_sub
  exact OMA.Mo495690.contradiction_of_embedding G_hat K_hat C_hat ι hι_inj hFrob hK_map eC
