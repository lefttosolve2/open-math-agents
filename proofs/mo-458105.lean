import OMAStatements.S_mo_458105

open scoped BigOperators

namespace Mo458105Complement

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem form_flip (ω : Form (E := E)) (hω : ∀ x, ω x x = 0) (x y : E) :
    ω x y = -ω y x := by
  have h := hω (x + y)
  simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h
  linarith

def Perp (ω : Form (E := E)) (a b : E) : Submodule ℝ E :=
  (ω a).ker ⊓ (ω b).ker

theorem mem_perp (ω : Form (E := E)) (a b x : E) :
    x ∈ Perp ω a b ↔ ω a x = 0 ∧ ω b x = 0 := Iff.rfl

def projection (ω : Form (E := E)) (a b x : E) : E :=
  x + (ω b x) • a - (ω a x) • b

theorem projection_mem (ω : Form (E := E)) (hω : ∀ x, ω x x = 0)
    (a b : E) (hab : ω a b = 1) (x : E) : projection ω a b x ∈ Perp ω a b := by
  have hba : ω b a = -1 := by rw [form_flip ω hω b a, hab]
  apply (mem_perp ω a b _).2
  constructor <;> simp [projection, hab, hba, hω]

theorem projection_eq_self (ω : Form (E := E)) (a b x : E) (hx : x ∈ Perp ω a b) :
    projection ω a b x = x := by
  obtain ⟨ha, hb⟩ := (mem_perp ω a b x).1 hx
  simp [projection, ha, hb]

theorem decompose (ω : Form (E := E)) (a b x : E) :
    x = projection ω a b x - (ω b x) • a + (ω a x) • b := by
  unfold projection
  abel

theorem perp_nondegenerate (ω : Form (E := E)) (hω : ∀ x, ω x x = 0)
    (hnd : ∀ z, (∀ x, ω z x = 0) → z = 0)
    (a b : E) (hab : ω a b = 1)
    (z : E) (hz : z ∈ Perp ω a b) (h : ∀ x ∈ Perp ω a b, ω z x = 0) : z = 0 := by
  obtain ⟨ha, hb⟩ := (mem_perp ω a b z).1 hz
  have hza : ω z a = 0 := by rw [form_flip ω hω z a, ha, neg_zero]
  have hzb : ω z b = 0 := by rw [form_flip ω hω z b, hb, neg_zero]
  apply hnd z
  intro x
  have hx := h _ (projection_mem ω hω a b hab x)
  simpa [projection, hza, hzb] using hx

@[simp] theorem a_apply_diag {n : ℕ} (i : Fin n) : a i (.inl i) = 1 := by
  simp [a]

@[simp] theorem b_apply_diag {n : ℕ} (i : Fin n) : b i (.inr i) = 1 := by
  simp [b]

theorem omega_formula (n : ℕ) (x y : V n) :
    omega n x y = ∑ i : Fin n, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := rfl

theorem omega_alt (n : ℕ) (x : V n) : omega n x x = 0 := by
  rw [omega_formula]
  exact Finset.sum_eq_zero fun i _ => by ring

@[simp] theorem omega_a_apply {n : ℕ} (i : Fin n) (x : V n) :
    omega n (a i) x = x (.inr i) := by
  classical
  rw [omega_formula, Finset.sum_eq_single i]
  · simp [a]
  · intro j hj hji
    simp [a, Pi.single_eq_of_ne, hji]
  · simp

@[simp] theorem omega_b_apply {n : ℕ} (i : Fin n) (x : V n) :
    omega n (b i) x = -x (.inl i) := by
  classical
  rw [omega_formula, Finset.sum_eq_single i]
  · simp [b]
  · intro j hj hji
    simp [b, Pi.single_eq_of_ne, hji]
  · simp

@[simp] theorem omega_a_b {n : ℕ} (i j : Fin n) :
    omega n (a i) (b j) = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [b]
  · simp [b, Pi.single_eq_of_ne, h]

@[simp] theorem omega_ab_same {n : ℕ} (i : Fin n) : omega n (a i) (b i) = 1 := by
  rw [omega_a_b, if_pos rfl]

@[simp] theorem omega_a_a {n : ℕ} (i j : Fin n) : omega n (a i) (a j) = 0 := by
  classical
  rw [omega_a_apply]
  simp [a]

@[simp] theorem omega_b_b {n : ℕ} (i j : Fin n) : omega n (b i) (b j) = 0 := by
  classical
  rw [omega_b_apply]
  simp [b]

theorem omega_nondegenerate (n : ℕ) (z : V n)
    (h : ∀ x, omega n z x = 0) : z = 0 := by
  funext j
  cases j with
  | inl i =>
      have hi := h (b i)
      rw [form_flip (omega n) (omega_alt n), omega_b_apply, neg_neg] at hi
      simpa using hi
  | inr i =>
      have hi := h (a i)
      rw [form_flip (omega n) (omega_alt n), omega_a_apply, neg_eq_zero] at hi
      simpa using hi

theorem mem_standard_perp {n : ℕ} (i : Fin n) (x : V n) :
    x ∈ Perp (omega n) (a i) (b i) ↔ x (.inl i) = 0 ∧ x (.inr i) = 0 := by
  rw [mem_perp, omega_a_apply, omega_b_apply, neg_eq_zero]
  exact and_comm

theorem a_mem_standard_perp {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    a j ∈ Perp (omega n) (a i) (b i) := by
  classical
  rw [mem_standard_perp]
  simp [a, Pi.single_eq_of_ne, h]

theorem b_mem_standard_perp {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    b j ∈ Perp (omega n) (a i) (b i) := by
  classical
  rw [mem_standard_perp]
  simp [b, Pi.single_eq_of_ne, h]

theorem standard_perp_eq_zero_if_subsingleton {n : ℕ} [Subsingleton (Fin n)]
    (i : Fin n) (x : V n) (hx : x ∈ Perp (omega n) (a i) (b i)) : x = 0 := by
  obtain ⟨hleft, hright⟩ := (mem_standard_perp i x).1 hx
  funext j
  cases j with
  | inl k => simpa [Subsingleton.elim k i] using hleft
  | inr k => simpa [Subsingleton.elim k i] using hright

end Mo458105Complement

open scoped TensorProduct

namespace Mo458105Wedge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem update_left (x y z : V) : Function.update (![x,y] : Fin 2 → V) 0 z = ![z,y] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem update_right (x y z : V) : Function.update (![x,y] : Fin 2 → V) 1 z = ![x,z] := by
  funext i
  fin_cases i <;> simp [Function.update]

@[simp] theorem wedge_add_left (x y z : V) :
    wedge (x + y) z = wedge x z + wedge y z := by
  simpa only [update_left, wedge] using
    (exteriorPower.ιMulti ℝ 2).map_update_add (![x,z] : Fin 2 → V) 0 x y

@[simp] theorem wedge_add_right (x y z : V) :
    wedge x (y + z) = wedge x y + wedge x z := by
  simpa only [update_right, wedge] using
    (exteriorPower.ιMulti ℝ 2).map_update_add (![x,y] : Fin 2 → V) 1 y z

@[simp] theorem wedge_smul_left (a : ℝ) (x y : V) :
    wedge (a • x) y = a • wedge x y := by
  simpa only [update_left, wedge] using
    (exteriorPower.ιMulti ℝ 2).map_update_smul (![x,y] : Fin 2 → V) 0 a x

@[simp] theorem wedge_smul_right (a : ℝ) (x y : V) :
    wedge x (a • y) = a • wedge x y := by
  simpa only [update_right, wedge] using
    (exteriorPower.ιMulti ℝ 2).map_update_smul (![x,y] : Fin 2 → V) 1 a y

@[simp] theorem wedge_self (x : V) : wedge x x = 0 := by
  exact (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq (![x,x] : Fin 2 → V)
    (i := 0) (j := 1) (by simp) (by decide)

@[simp] theorem wedge_zero_left (y : V) : wedge 0 y = 0 := by
  simpa using wedge_smul_left 0 y y

@[simp] theorem wedge_zero_right (x : V) : wedge x 0 = 0 := by
  simpa using wedge_smul_right 0 x x

theorem wedge_swap (x y : V) : wedge y x = -wedge x y := by
  have h : wedge y x + wedge x y = 0 := by
    simpa only [wedge_add_left, wedge_add_right, wedge_self x, wedge_self y, zero_add, add_zero] using wedge_self (x+y)
  exact eq_neg_of_add_eq_zero_left h

theorem wedge_span : Submodule.span ℝ (Set.range (fun p : V × V => wedge p.1 p.2)) = ⊤ := by
  have hs : Set.range (fun p : V × V => wedge p.1 p.2) =
      Set.range (exteriorPower.ιMulti ℝ 2 (M := V)) := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨![x, y], rfl⟩
    · rintro ⟨f, rfl⟩
      refine ⟨(f 0, f 1), ?_⟩
      have he : (![f 0, f 1] : Fin 2 → V) = f := by
        funext i
        fin_cases i <;> simp
      simp [wedge, he]
  rw [hs, exteriorPower.ιMulti_span]

noncomputable def wedgeAction (g : V ≃ₗ[ℝ] V) : (⋀[ℝ]^2 V) ≃ₗ[ℝ] (⋀[ℝ]^2 V) where
  toLinearMap := exteriorPower.map 2 g.toLinearMap
  invFun := exteriorPower.map 2 g.symm.toLinearMap
  left_inv w := by
    change ((exteriorPower.map 2 g.symm.toLinearMap).comp
      (exteriorPower.map 2 g.toLinearMap)) w = w
    rw [← exteriorPower.map_comp]
    simp
  right_inv w := by
    change ((exteriorPower.map 2 g.toLinearMap).comp
      (exteriorPower.map 2 g.symm.toLinearMap)) w = w
    rw [← exteriorPower.map_comp]
    simp

@[simp] theorem wedgeAction_apply (g : V ≃ₗ[ℝ] V) (x y : V) :
    wedgeAction g (wedge x y) = wedge (g x) (g y) := by
  change exteriorPower.map 2 g.toLinearMap (exteriorPower.ιMulti ℝ 2 ![x, y]) = _
  rw [exteriorPower.map_apply_ιMulti]
  have he : g.toLinearMap ∘ (![x, y] : Fin 2 → V) = ![g x, g y] := by
    funext i
    fin_cases i <;> simp
  simpa only [he, wedge]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem mem_symFixed (w : U ⊗[ℝ] U) :
    w ∈ symFixed U ↔ TensorProduct.comm ℝ U U w = w := by
  simp only [symFixed, LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe,
    LinearMap.id_apply, sub_eq_zero]

@[simp] theorem symPair_add_left (x y z : U) :
    symPair (x+y) z = symPair x z + symPair y z := by
  simp [symPair, TensorProduct.add_tmul, TensorProduct.tmul_add, add_add_add_comm]

@[simp] theorem symPair_add_right (x y z : U) :
    symPair x (y+z) = symPair x y + symPair x z := by
  simp [symPair, TensorProduct.add_tmul, TensorProduct.tmul_add, add_add_add_comm]

@[simp] theorem symPair_smul_left (a : ℝ) (x y : U) :
    symPair (a • x) y = a • symPair x y := by
  simp only [symPair, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

@[simp] theorem symPair_smul_right (a : ℝ) (x y : U) :
    symPair x (a • y) = a • symPair x y := by
  simp only [symPair, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

theorem symPair_comm (x y : U) : symPair x y = symPair y x := add_comm _ _

@[simp] theorem symPair_map (g : U →ₗ[ℝ] U) (x y : U) :
    TensorProduct.map g g (symPair x y) = symPair (g x) (g y) := by
  simp [symPair]

theorem symPair_span : Submodule.span ℝ (Set.range (fun p : U × U => symPair p.1 p.2)) =
    symFixed U := by
  let S := Submodule.span ℝ (Set.range (fun p : U × U => symPair p.1 p.2))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change symPair x y ∈ symFixed U
    rw [mem_symFixed]
    simp [symPair, add_comm]
  · intro w hw
    have h : w + TensorProduct.comm ℝ U U w ∈ S := by
      clear hw
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [TensorProduct.comm_tmul]
        exact Submodule.subset_span ⟨(x, y), rfl⟩
      | add a b ha hb =>
        simpa only [map_add, add_add_add_comm] using S.add_mem ha hb
    rw [(mem_symFixed w).mp hw, ← two_smul ℝ w] at h
    have hh := S.smul_mem (2⁻¹ : ℝ) h
    simpa only [smul_smul, inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by exact two_ne_zero), one_smul] using hh

end Mo458105Wedge

namespace Mo458105Transvection

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem skew (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hω : ∀ v, ω v v = 0) (x y : V) :
    ω x y = -ω y x := by
  have h := hω (x + y)
  simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h
  linarith

private def shift (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) (t : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + (ω u).smulRight (t • u)

private theorem shift_apply (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) (t : ℝ) (z : V) :
    shift ω u t z = z + (t * ω u z) • u := by
  simp [shift, LinearMap.smulRight_apply, smul_smul, mul_comm]

private theorem shift_cancel (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {u : V}
    (hu : ω u u = 0) (t : ℝ) (z : V) :
    shift ω u (-t) (shift ω u t z) = z := by
  rw [shift_apply, shift_apply]
  simp only [map_add, map_smul, smul_eq_mul, hu, mul_zero, add_zero, neg_mul, neg_smul]
  abel

private def transvection (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V)
    (hu : ω u u = 0) (t : ℝ) : V ≃ₗ[ℝ] V :=
  { shift ω u t with
    invFun := shift ω u (-t)
    left_inv := shift_cancel ω hu t
    right_inv := fun z => by
      change shift ω u t (shift ω u (-t) z) = z
      simpa only [neg_neg] using shift_cancel ω hu (-t) z }

private theorem transvection_apply (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V)
    (hu : ω u u = 0) (t : ℝ) (z : V) :
    transvection ω u hu t z = z + (t * ω u z) • u := shift_apply ω u t z

private theorem transvection_preserves (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hω : ∀ v, ω v v = 0) (u : V) (t : ℝ) (v w : V) :
    ω (transvection ω u (hω u) t v) (transvection ω u (hω u) t w) = ω v w := by
  simp only [transvection_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hω u, mul_zero, add_zero]
  rw [skew ω hω v u]
  ring

private def Supported (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (U : Submodule ℝ V)
    (e : V ≃ₗ[ℝ] V) : Prop :=
  (∀ v w, ω (e v) (e w) = ω v w) ∧
    (∀ z, (∀ u ∈ U, ω u z = 0) → e z = z) ∧
    (∀ v ∈ U, e v ∈ U)

private theorem support_refl (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (U : Submodule ℝ V) :
    Supported ω U (LinearEquiv.refl ℝ V) := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩

private theorem support_trans {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {U : Submodule ℝ V}
    {e e' : V ≃ₗ[ℝ] V} (he : Supported ω U e) (he' : Supported ω U e') :
    Supported ω U (e.trans e') := by
  refine ⟨fun v w => ?_, fun z hz => ?_, fun v hv => he'.2.2 _ (he.2.2 _ hv)⟩
  · change ω (e' (e v)) (e' (e w)) = ω v w
    rw [he'.1, he.1]
  · change e' (e z) = z
    rw [he.2.1 _ hz, he'.2.1 _ hz]

private theorem move_direct (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hω : ∀ v, ω v v = 0)
    (U : Submodule ℝ V) {a b : V} (ha : a ∈ U) (hb : b ∈ U) (hab : ω b a ≠ 0) :
    ∃ e : V ≃ₗ[ℝ] V, Supported ω U e ∧ e a = b ∧
      ∀ c, ω (b - a) c = 0 → e c = c := by
  let u := b - a
  let t := (ω b a)⁻¹
  let e := transvection ω u (hω u) t
  have hu : u ∈ U := U.sub_mem hb ha
  have fixed (c : V) (hc : ω u c = 0) : e c = c := by
    change transvection ω u (hω u) t c = c
    rw [transvection_apply, hc, mul_zero, zero_smul, add_zero]
  refine ⟨e, ⟨transvection_preserves ω hω u t, fun c hc => fixed c (hc u hu), ?_⟩, ?_, fixed⟩
  · intro c hc
    change transvection ω u (hω u) t c ∈ U
    rw [transvection_apply]
    exact U.add_mem hc (U.smul_mem _ hu)
  · change transvection ω u (hω u) t a = b
    have hua : ω u a = ω b a := by simp [u, map_sub, hω]
    rw [transvection_apply, hua]
    change a + ((ω b a)⁻¹ * ω b a) • (b - a) = b
    rw [inv_mul_cancel₀ hab, one_smul]
    abel

private theorem move_first (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hω : ∀ v, ω v v = 0)
    (U : Submodule ℝ V) {x y x' y' : V} (hx : x ∈ U) (hy : y ∈ U)
    (hx' : x' ∈ U) (hy' : y' ∈ U) (h : ω x y = 1) (h' : ω x' y' = 1) :
    ∃ e : V ≃ₗ[ℝ] V, Supported ω U e ∧ e x = x' := by
  by_cases hxx' : ω x' x = 0
  · have hyx : ω y x = -1 := by rw [skew ω hω y x, h]
    have hw : ∃ w ∈ U, ω w x ≠ 0 ∧ ω x' w ≠ 0 := by
      by_cases hy'₀ : ω x' y = 0
      · by_cases hsum : ω (y + y') x = 0
        · refine ⟨y + (2 : ℝ) • y', U.add_mem hy (U.smul_mem _ hy'), ?_, ?_⟩
          · have hs : ω y x + ω y' x = 0 := by simpa using hsum
            have ht : ω (y + (2 : ℝ) • y') x = ω y x + 2 * ω y' x := by
              simp [map_add, map_smul, smul_eq_mul]
            rw [ht]
            intro hz
            linarith
          · simp [map_add, map_smul, smul_eq_mul, hy'₀, h']
        · refine ⟨y + y', U.add_mem hy hy', hsum, ?_⟩
          simp [hy'₀, h']
      · exact ⟨y, hy, by rw [hyx]; norm_num, hy'₀⟩
    obtain ⟨w, hwU, hwx, hx'w⟩ := hw
    obtain ⟨e, he, hex, _⟩ := move_direct ω hω U hx hwU hwx
    obtain ⟨e', he', he'w, _⟩ := move_direct ω hω U hwU hx' hx'w
    exact ⟨e.trans e', support_trans he he', by
      change e' (e x) = x'
      rw [hex, he'w]⟩
  · obtain ⟨e, he, hex, _⟩ := move_direct ω hω U hx hx' hxx'
    exact ⟨e, he, hex⟩

private theorem move_second (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hω : ∀ v, ω v v = 0)
    (U : Submodule ℝ V) {x a b : V} (hx : x ∈ U) (ha : a ∈ U)
    (hb : b ∈ U) (ha₁ : ω x a = 1) (hb₁ : ω x b = 1) :
    ∃ e : V ≃ₗ[ℝ] V, Supported ω U e ∧ e x = x ∧ e a = b := by
  have hax : ω a x = -1 := by rw [skew ω hω a x, ha₁]
  have hbx : ω b x = -1 := by rw [skew ω hω b x, hb₁]
  by_cases hab : ω b a = 0
  · let w := a + x
    have hw : w ∈ U := U.add_mem ha hx
    have hwa : ω w a ≠ 0 := by simp [w, hω, ha₁]
    have hbw : ω b w ≠ 0 := by simp [w, hab, hbx]
    obtain ⟨e, he, hea, hefix⟩ := move_direct ω hω U ha hw hwa
    obtain ⟨e', he', he'w, he'fix⟩ := move_direct ω hω U hw hb hbw
    have he₀ := hefix x (by simp [w, hω])
    have he'₀ := he'fix x (by simp [w, hω, hax, hbx])
    exact ⟨e.trans e', support_trans he he', by
      change e' (e x) = x
      rw [he₀, he'₀], by
      change e' (e a) = b
      rw [hea, he'w]⟩
  · obtain ⟨e, he, hea, hefix⟩ := move_direct ω hω U ha hb hab
    exact ⟨e, he, hefix x (by simp [hax, hbx]), hea⟩

theorem pair_move (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hω : ∀ x, ω x x = 0)
    (U : Submodule ℝ V) {x y x' y' : V} (hx : x ∈ U) (hy : y ∈ U)
    (hx' : x' ∈ U) (hy' : y' ∈ U) (h : ω x y = 1) (h' : ω x' y' = 1) :
    ∃ e : V ≃ₗ[ℝ] V, e x = x' ∧ e y = y' ∧
      (∀ v w, ω (e v) (e w) = ω v w) ∧
      (∀ z, (∀ u ∈ U, ω u z = 0) → e z = z) ∧
      (∀ v ∈ U, e v ∈ U) := by
  obtain ⟨e, he, hex⟩ := move_first ω hω U hx hy hx' hy' h h'
  have hey : ω x' (e y) = 1 := by rw [← hex, he.1, h]
  obtain ⟨e', he', he'x', he'y⟩ := move_second ω hω U hx' (he.2.2 y hy) hy' hey h'
  refine ⟨e.trans e', ?_, ?_, support_trans he he'⟩
  · change e' (e x) = x'
    rw [hex, he'x']
  · exact he'y

end

end Mo458105Transvection

open scoped TensorProduct

namespace OMA.S_mo_458105

open Mo458105Complement Mo458105Wedge

variable {n : ℕ}

private noncomputable def p (i : Fin n) : Biv n := wedge (a i) (b i)

private theorem gen (g : V n ≃ₗ[ℝ] V n) (hg : Preserving g) (i j : Fin n) :
    symPair (wedge (g (a i)) (g (b i))) (wedge (g (a j)) (g (b j))) ∈ SymOrbit n :=
  Submodule.subset_span ⟨g, hg, i, j, rfl⟩

private theorem id_preserving : Preserving (LinearEquiv.refl ℝ (V n)) := fun _ _ => rfl

private theorem action_mem (g : V n ≃ₗ[ℝ] V n) (hg : Preserving g)
    {t : Biv n ⊗[ℝ] Biv n} (ht : t ∈ SymOrbit n) :
    TensorProduct.map (wedgeAction g).toLinearMap (wedgeAction g).toLinearMap t ∈ SymOrbit n := by
  let L := TensorProduct.map (wedgeAction g).toLinearMap (wedgeAction g).toLinearMap
  change t ∈ (SymOrbit n).comap L
  apply (Submodule.span_le.mpr ?_) ht
  rintro _ ⟨h, hh, i, j, rfl⟩
  change L _ ∈ SymOrbit n
  have hgh : Preserving (h.trans g) := by
    intro x y
    change omega n (g (h x)) (g (h y)) = _
    rw [hg, hh]
  simpa only [L, symPair_map, LinearEquiv.coe_coe, wedgeAction_apply, LinearEquiv.trans_apply]
    using gen (h.trans g) hgh i j

private theorem normalized_pair {x y : V n} (h : omega n x y ≠ 0) :
    omega n x ((omega n x y)⁻¹ • y) = 1 := by
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]

private theorem scale_wedge {x y : V n} (h : omega n x y ≠ 0) :
    wedge x y = omega n x y • wedge x ((omega n x y)⁻¹ • y) := by
  rw [wedge_smul_right, smul_smul, mul_inv_cancel₀ h, one_smul]

private theorem pair_on_top (i : Fin n) {x y : V n} (hxy : omega n x y = 1) :
    ∃ g : V n ≃ₗ[ℝ] V n, g (a i) = x ∧ g (b i) = y ∧ Preserving g := by
  obtain ⟨g, hx, hy, hg, _, _⟩ := Mo458105Transvection.pair_move
    (omega n) (omega_alt n) ⊤ (x := a i) (y := b i) (x' := x) (y' := y)
    (by simp) (by simp) (by simp) (by simp) (omega_ab_same i) hxy
  exact ⟨g, hx, hy, hg⟩

private theorem add_wedge {U : Submodule ℝ (V n)}
    (hnd : ∀ x ∈ U, (∀ y ∈ U, omega n x y = 0) → x = 0)
    {x y : V n} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ 0) (hxy : omega n x y = 0) :
    ∃ z ∈ U, omega n x z ≠ 0 ∧ omega n x (y + z) ≠ 0 ∧ omega n x (y - z) ≠ 0 := by
  classical
  have h : ∃ z ∈ U, omega n x z ≠ 0 := by
    by_contra! hh
    exact hne (hnd x hx hh)
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, h, ?_, ?_⟩
  · simpa only [map_add, hxy, zero_add] using h
  · simpa only [map_sub, hxy, zero_sub, neg_ne_zero] using h

private theorem square_nonzero (i : Fin n) {x y : V n} (hxy : omega n x y ≠ 0) :
    symPair (wedge x y) (wedge x y) ∈ SymOrbit n := by
  obtain ⟨g, hx, hy, hg⟩ := pair_on_top i (normalized_pair hxy)
  have h := gen g hg i i
  rw [hx, hy] at h
  rw [scale_wedge hxy, symPair_smul_left, symPair_smul_right]
  exact (SymOrbit n).smul_mem _ ((SymOrbit n).smul_mem _ h)

private theorem pair_zero_left (x : Biv n) : symPair 0 x = 0 := by simp [symPair]
private theorem pair_zero_right (x : Biv n) : symPair x 0 = 0 := by simp [symPair]

private theorem wedge_sub_right (x y z : V n) :
    wedge x (y - z) = wedge x y - wedge x z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ z, wedge_add_right, wedge_smul_right]
  module

private theorem wedge_sub_left (x y z : V n) :
    wedge (x - y) z = wedge x z - wedge y z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, wedge_add_left, wedge_smul_left]
  module

private theorem pair_sub_left (x y z : Biv n) :
    symPair (x - y) z = symPair x z - symPair y z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, symPair_add_left, symPair_smul_left]
  module

private theorem pair_sub_right (x y z : Biv n) :
    symPair x (y - z) = symPair x y - symPair x z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ z, symPair_add_right, symPair_smul_right]
  module

private theorem orbit_sub {x y : Biv n ⊗[ℝ] Biv n}
    (hx : x ∈ SymOrbit n) (hy : y ∈ SymOrbit n) : x - y ∈ SymOrbit n := by
  have hn : (-1 : ℝ) • y = -y := by module
  rw [sub_eq_add_neg, ← hn]
  exact (SymOrbit n).add_mem hx ((SymOrbit n).smul_mem (-1 : ℝ) hy)

private theorem square_all (i : Fin n) (x y : V n) :
    symPair (wedge x y) (wedge x y) ∈ SymOrbit n := by
  by_cases hx : x = 0
  · simp [hx, pair_zero_left]
  by_cases hxy : omega n x y = 0
  · obtain ⟨z, _, hz, ha, hb⟩ := add_wedge
      (U := ⊤) (fun x _ h => omega_nondegenerate n x (fun y => h y (by simp)))
      (x := x) (y := y) (by simp) (by simp) hx hxy
    have hplus := square_nonzero i ha
    have hminus := square_nonzero i hb
    have hw := orbit_sub
      ((SymOrbit n).smul_mem (1/2 : ℝ) ((SymOrbit n).add_mem hplus hminus))
      (square_nonzero i hz)
    convert hw using 1
    simp only [wedge_add_right, wedge_sub_right, symPair_add_left, symPair_add_right,
      pair_sub_left, pair_sub_right]
    module
  · exact square_nonzero i hxy

private theorem pair_shared_a (i : Fin n) (z : V n) :
    symPair (p i) (wedge (a i) z) ∈ SymOrbit n := by
  have h := (SymOrbit n).smul_mem (1/4 : ℝ) (orbit_sub
    (square_all i (a i) (b i + z)) (square_all i (a i) (b i - z)))
  convert h using 1
  simp only [p, wedge_add_right, wedge_sub_right, symPair_add_left, symPair_add_right,
    pair_sub_left, pair_sub_right, symPair_comm (wedge (a i) z) (wedge (a i) (b i))]
  module

private theorem pair_shared_b (i : Fin n) (z : V n) :
    symPair (p i) (wedge z (b i)) ∈ SymOrbit n := by
  have h := (SymOrbit n).smul_mem (1/4 : ℝ) (orbit_sub
    (square_all i (a i + z) (b i)) (square_all i (a i - z) (b i)))
  convert h using 1
  simp only [p, wedge_add_left, wedge_sub_left, symPair_add_left, symPair_add_right,
    pair_sub_left, pair_sub_right, symPair_comm (wedge z (b i)) (wedge (a i) (b i))]
  module

private theorem pair_perp_nonzero (i j : Fin n) (hji : j ≠ i) {x y : V n}
    (hx : x ∈ Perp (omega n) (a i) (b i)) (hy : y ∈ Perp (omega n) (a i) (b i))
    (hxy : omega n x y ≠ 0) :
    symPair (p i) (wedge x y) ∈ SymOrbit n := by
  have ha := a_mem_standard_perp (Ne.symm hji)
  have hb := b_mem_standard_perp (Ne.symm hji)
  have hy' := (Perp (omega n) (a i) (b i)).smul_mem (omega n x y)⁻¹ hy
  obtain ⟨g, hgx, hgy, hg, hfix, _⟩ := Mo458105Transvection.pair_move (omega n) (omega_alt n)
    (Perp (omega n) (a i) (b i)) ha hb hx hy' (omega_ab_same j) (normalized_pair hxy)
  have hfa : g (a i) = a i := hfix _ (fun z hz => by
    rw [form_flip _ (omega_alt n), ((mem_perp _ _ _ _).1 hz).1, neg_zero])
  have hfb : g (b i) = b i := hfix _ (fun z hz => by
    rw [form_flip _ (omega_alt n), ((mem_perp _ _ _ _).1 hz).2, neg_zero])
  have h := gen g hg i j
  rw [hfa, hfb, hgx, hgy] at h
  rw [scale_wedge hxy, symPair_smul_right]
  exact (SymOrbit n).smul_mem _ h

private theorem pair_perp (i : Fin n) {x y : V n}
    (hx : x ∈ Perp (omega n) (a i) (b i)) (hy : y ∈ Perp (omega n) (a i) (b i)) :
    symPair (p i) (wedge x y) ∈ SymOrbit n := by
  classical
  by_cases h : ∃ j : Fin n, j ≠ i
  · obtain ⟨j, hji⟩ := h
    by_cases hx0 : x = 0
    · simp [hx0, pair_zero_right]
    by_cases hxy : omega n x y = 0
    · obtain ⟨z, hz, hzx, hplus, _⟩ := add_wedge
        (perp_nondegenerate (omega n) (omega_alt n) (omega_nondegenerate n)
          (a i) (b i) (omega_ab_same i)) hx hy hx0 hxy
      have h1 := pair_perp_nonzero i j hji hx (Submodule.add_mem _ hy hz) hplus
      have h2 := pair_perp_nonzero i j hji hx hz hzx
      have h3 := orbit_sub h1 h2
      simp only [wedge_add_right, symPair_add_right] at h3
      convert h3 using 1
      abel
    · exact pair_perp_nonzero i j hji hx hy hxy
  · have hi (j : Fin n) : j = i := by
      by_contra hj
      exact h ⟨j, hj⟩
    have hx1 := ((mem_perp _ _ _ _).1 hx).1
    have hx2 := ((mem_perp _ _ _ _).1 hx).2
    have hx0 : x = 0 := by
      funext k
      rcases k with j | j
      · rw [hi j]
        simpa using hx2
      · rw [hi j]
        simpa using hx1
    simp [hx0, pair_zero_right]

private theorem pair_first (i : Fin n) (x y : V n) :
    symPair (p i) (wedge x y) ∈ SymOrbit n := by
  let P := projection (omega n) (a i) (b i)
  let A := omega n (a i)
  let B := omega n (b i)
  have px := projection_mem (omega n) (omega_alt n) (a i) (b i) (omega_ab_same i) x
  have py := projection_mem (omega n) (omega_alt n) (a i) (b i) (omega_ab_same i) y
  have hA (z : V n) : symPair (p i) (wedge z (a i)) ∈ SymOrbit n := by
    rw [wedge_swap (a i) z, ← neg_one_smul ℝ (wedge (a i) z), symPair_smul_right]
    exact (SymOrbit n).smul_mem _ (pair_shared_a i z)
  have hB (z : V n) : symPair (p i) (wedge (b i) z) ∈ SymOrbit n := by
    rw [wedge_swap z (b i), ← neg_one_smul ℝ (wedge z (b i)), symPair_smul_right]
    exact (SymOrbit n).smul_mem _ (pair_shared_b i z)
  have hx : x = P x - B x • a i + A x • b i := decompose _ _ _ _
  have hy : y = P y - B y • a i + A y • b i := decompose _ _ _ _
  have hxy : symPair (p i) (wedge x (P y)) ∈ SymOrbit n := by
    rw [show wedge x (P y) = wedge (P x - B x • a i + A x • b i) (P y) from
      congrArg (fun z => wedge z (P y)) hx]
    simp only [wedge_add_left, wedge_sub_left, wedge_smul_left, symPair_add_right,
      pair_sub_right, symPair_smul_right]
    exact (SymOrbit n).add_mem (orbit_sub (pair_perp i px py)
      ((SymOrbit n).smul_mem _ (pair_shared_a i (P y))))
      ((SymOrbit n).smul_mem _ (hB (P y)))
  rw [show wedge x y = wedge x (P y - B y • a i + A y • b i) from
    congrArg (wedge x) hy]
  simp only [wedge_add_right, wedge_sub_right, wedge_smul_right, symPair_add_right,
    pair_sub_right, symPair_smul_right]
  exact (SymOrbit n).add_mem (orbit_sub hxy ((SymOrbit n).smul_mem _ (hA x)))
    ((SymOrbit n).smul_mem _ (pair_shared_b i x))

private theorem pair_arbitrary_nonzero (i : Fin n) {x y : V n} (hxy : omega n x y ≠ 0)
    (z w : V n) : symPair (wedge x y) (wedge z w) ∈ SymOrbit n := by
  obtain ⟨g, hx, hy, hg⟩ := pair_on_top i (normalized_pair hxy)
  have hh := action_mem g hg (pair_first i (g.symm z) (g.symm w))
  have h : symPair (wedge x ((omega n x y)⁻¹ • y)) (wedge z w) ∈ SymOrbit n := by
    simpa only [p, symPair_map, LinearEquiv.coe_coe, wedgeAction_apply, hx, hy,
      LinearEquiv.apply_symm_apply] using hh
  rw [scale_wedge hxy, symPair_smul_left]
  exact (SymOrbit n).smul_mem _ h

private theorem pair_simple (i : Fin n) (x y z w : V n) :
    symPair (wedge x y) (wedge z w) ∈ SymOrbit n := by
  by_cases hx : x = 0
  · simp [hx, pair_zero_left]
  by_cases hxy : omega n x y = 0
  · obtain ⟨v, _, hv, hp, _⟩ := add_wedge (U := ⊤)
      (fun x _ h => omega_nondegenerate n x (fun y => h y (by simp)))
      (x := x) (y := y) (by simp) (by simp) hx hxy
    have h1 := pair_arbitrary_nonzero i hp z w
    have h2 := pair_arbitrary_nonzero i hv z w
    have h3 := orbit_sub h1 h2
    simp only [wedge_add_right, symPair_add_left] at h3
    convert h3 using 1
    abel
  · exact pair_arbitrary_nonzero i hxy z w

private theorem wedge_induction (P : Biv n → Prop)
    (hp : ∀ x y : V n, P (wedge x y))
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : ℝ) x, P x → P (c • x)) (x : Biv n) : P x := by
  have hx : x ∈ Submodule.span ℝ (Set.range (fun q : V n × V n => wedge q.1 q.2)) := by
    rw [wedge_span]
    exact Submodule.mem_top
  exact Submodule.span_induction (fun z hz => by obtain ⟨⟨a,b⟩, rfl⟩ := hz; exact hp a b)
    h0 (fun x y _ _ => ha x y) (fun c x _ => hs c x) hx

private theorem main_aux (n : ℕ) : SymOrbit n = symFixed (Biv n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, _, i, j, rfl⟩
    exact (mem_symFixed _).mpr (by simp [symPair, add_comm])
  · rw [← symPair_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩, rfl⟩
    rcases n with _ | n
    · have hz : ∀ a b : V 0, wedge a b = 0 := by
        intro a b
        have ha : a = 0 := Subsingleton.elim _ _
        simp [ha]
      exact wedge_induction (fun x => symPair x y ∈ SymOrbit 0)
        (fun a b => by simp [hz, pair_zero_left]) (by simp [pair_zero_left])
        (fun x x' h h' => by simpa using (SymOrbit 0).add_mem h h')
        (fun c x h => by simpa using (SymOrbit 0).smul_mem c h) x
    · exact wedge_induction (fun x => symPair x y ∈ SymOrbit (n+1))
        (fun a b => wedge_induction (fun y => symPair (wedge a b) y ∈ SymOrbit (n+1))
          (fun c d => pair_simple (0 : Fin (n+1)) a b c d) (by simp [pair_zero_right])
          (fun y y' h h' => by simpa using (SymOrbit (n+1)).add_mem h h')
          (fun c y h => by simpa using (SymOrbit (n+1)).smul_mem c h) y)
        (by simp [pair_zero_left])
        (fun x x' h h' => by simpa using (SymOrbit (n+1)).add_mem h h')
        (fun c x h => by simpa using (SymOrbit (n+1)).smul_mem c h) x

end OMA.S_mo_458105

theorem OMA.solution : type_of% @OMA.S_mo_458105.main :=
  OMA.S_mo_458105.main_aux
