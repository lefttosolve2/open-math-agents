import OMAStatements.S_mo_59617

namespace OMA.P_mo_59617

/-- The twist `b ↦ 3 ^ b` of `ZMod 5` into the units of `ZMod 11` (`3` has order `5`). -/
def tw (b : ZMod 5) : ZMod 11 := 3 ^ b.val

theorem tw_add : ∀ b d : ZMod 5, tw (b + d) = tw b * tw d := by decide

theorem tw_zero : tw 0 = 1 := by decide

/-- The group `C₁₁ ⋊ C₅` of order `55`. -/
structure G where
  a : ZMod 11
  b : ZMod 5
deriving DecidableEq, Fintype

instance : Mul G := ⟨fun x y => ⟨x.a + tw x.b * y.a, x.b + y.b⟩⟩
instance : One G := ⟨⟨0, 0⟩⟩
instance : Inv G := ⟨fun x => ⟨-(tw (-x.b) * x.a), -x.b⟩⟩

theorem G.ext' {x y : G} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem mul_a (x y : G) : (x * y).a = x.a + tw x.b * y.a := rfl
@[simp] theorem mul_b (x y : G) : (x * y).b = x.b + y.b := rfl
@[simp] theorem one_a : (1 : G).a = 0 := rfl
@[simp] theorem one_b : (1 : G).b = 0 := rfl
@[simp] theorem inv_a (x : G) : x⁻¹.a = -(tw (-x.b) * x.a) := rfl
@[simp] theorem inv_b (x : G) : x⁻¹.b = -x.b := rfl

instance : Group G :=
  Group.ofLeftAxioms
    (fun x y z => G.ext' (by simp [tw_add]; ring) (by simp; ring))
    (fun x => G.ext' (by simp [tw_zero]) (by simp))
    (fun x => G.ext' (by simp) (by simp))

/-- The projection onto `C₅`. -/
def proj : G →* Multiplicative (ZMod 5) where
  toFun x := Multiplicative.ofAdd x.b
  map_one' := rfl
  map_mul' _ _ := rfl

def x0 : G := ⟨1, 0⟩
def b0 : G := ⟨0, 1⟩

theorem decomp : ∀ g : G, g = x0 ^ g.a.val * b0 ^ g.b.val := by decide +kernel

theorem gen : Subgroup.closure (Set.range ![x0, b0]) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [decomp g]
  refine Subgroup.mul_mem _ (Subgroup.pow_mem _ ?_ _) (Subgroup.pow_mem _ ?_ _)
  · exact Subgroup.subset_closure ⟨0, rfl⟩
  · exact Subgroup.subset_closure ⟨1, rfl⟩

theorem x0_pow : x0 ^ 11 = 1 := by decide +kernel

theorem rel : b0 * x0 * b0⁻¹ = x0 ^ 3 := by decide +kernel

theorem order11 : ∀ z : G, z ^ 11 = 1 → z.b = 0 := by decide +kernel

theorem conj3 : ∀ y z : G, z.b = 0 → z ≠ 1 → y * z * y⁻¹ = z ^ 3 → y.b = 1 := by
  decide +kernel

theorem proj_comp (φ : G ≃* G) : proj.comp φ.toMonoidHom = proj := by
  have hx : (φ x0).b = 0 := order11 _ (by rw [← map_pow, x0_pow, map_one])
  have hne : φ x0 ≠ 1 := by
    intro h
    have : x0 = 1 := φ.injective (h.trans (map_one φ).symm)
    exact absurd this (by decide)
  have hb : (φ b0).b = 1 :=
    conj3 _ _ hx hne (by rw [← map_inv, ← map_mul, ← map_mul, rel, map_pow])
  refine MonoidHom.eq_of_eqOn_dense gen ?_
  intro g hg
  obtain ⟨i, rfl⟩ := hg
  fin_cases i
  · show Multiplicative.ofAdd (φ x0).b = Multiplicative.ofAdd x0.b
    rw [hx]; rfl
  · show Multiplicative.ofAdd (φ b0).b = Multiplicative.ofAdd b0.b
    rw [hb]; rfl

theorem pow6 : ∀ m : Multiplicative (ZMod 5), m ^ 6 = 1 → m = 1 := by decide

end OMA.P_mo_59617

open OMA.P_mo_59617 in
theorem OMA.solution : type_of% @OMA.S_mo_59617.main := by
  intro h
  obtain ⟨φ, hφ⟩ := h 7 (by norm_num) (by norm_num) G (by decide +kernel) 2 ![x0, b0]
    (by norm_num) gen
  set N := Subgroup.normalClosure (Set.range fun i => ![x0, b0] i * (φ (![x0, b0] i))⁻¹)
  have hN : N ≤ proj.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
    have := congrArg (fun f => f (![x0, b0] i)) (proj_comp φ)
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [show proj (φ (![x0, b0] i)) = proj (![x0, b0] i) from this, mul_inv_cancel]
  let π' : G ⧸ N →* Multiplicative (ZMod 5) := QuotientGroup.lift N proj hN
  have hle : Subgroup.closure {x : G ⧸ N | x ^ (7 - 1) = 1} ≤ π'.ker := by
    rw [Subgroup.closure_le]
    intro x hx
    exact pow6 _ (by rw [← map_pow]; exact (congrArg π' hx).trans (map_one π'))
  rw [hφ] at hle
  have h1 : π' (QuotientGroup.mk b0) = 1 := hle (Subgroup.mem_top _)
  have h2 : proj b0 = 1 := by simpa [π', QuotientGroup.lift_mk] using h1
  exact absurd h2 (by decide)
