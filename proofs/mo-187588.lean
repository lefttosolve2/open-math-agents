import OMAStatements.S_mo_187588
open OMA.S_mo_187588
open Matrix

namespace Mo187588

abbrev I := Fin 2 ⊕ Fin 2
abbrev F := ZMod 2
abbrev G := Matrix.symplecticGroup (Fin 2) F
abbrev V := I → F

abbrev i0 : I := Sum.inl 0
abbrev i1 : I := Sum.inl 1
abbrev i2 : I := Sum.inr 0
abbrev i3 : I := Sum.inr 1

def v4 (a b c d : F) : V := Sum.elim ![a, b] ![c, d]

def q (s v : V) : F :=
  v i0 * v i2 + v i1 * v i3 + (v i0 * s i0 + v i1 * s i1 + v i2 * s i2 + v i3 * s i3)

def arf (s : V) : F := s i0 * s i2 + s i1 * s i3

def labels (k : Fin 6) : V :=
  ![v4 1 0 1 0, v4 1 0 1 1, v4 1 1 1 0, v4 0 1 0 1, v4 0 1 1 1, v4 1 1 0 1] k

lemma labels_complete : ∀ s : V, arf s = 1 ↔ ∃ k, labels k = s := by decide

lemma labels_injective : Function.Injective labels := by
  intro i j h
  have hh : ∀ i j : Fin 6, (∀ k : I, labels i k = labels j k) → i = j := by decide
  exact hh i j (congrFun h)

lemma vectors_separated :
    ∀ v w : V, (∀ i : Fin 6, q (labels i) v = q (labels i) w) → v = w := by decide

lemma add_self_f (x : F) : x + x = 0 := by
  have h : ∀ x : F, x + x = 0 := by decide
  exact h x

lemma symplectic_pairing (v w : V) : (v ᵥ* Matrix.J (Fin 2) F) ⬝ᵥ w =
    v i2 * w i0 + v i3 * w i1 + v i0 * w i2 + v i1 * w i3 := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
  ring

lemma preserve_pairing (a : G) (v w : V) :
    ((v ᵥ* a.val) ᵥ* Matrix.J (Fin 2) F) ⬝ᵥ (w ᵥ* a.val) =
    (v ᵥ* Matrix.J (Fin 2) F) ⬝ᵥ w := by
  have h : w ᵥ* a.val = a.valᵀ *ᵥ w := by rw [Matrix.mulVec_transpose]
  rw [h]
  rw [Matrix.dotProduct_mulVec]
  simp only [Matrix.vecMul_vecMul]
  rw [show a.val * Matrix.J (Fin 2) F * a.valᵀ = Matrix.J (Fin 2) F from a.property]

def e (i : I) : V := Pi.single i 1

lemma q_e : ∀ (s : V) (i : I), q s (e i) = s i := by decide

lemma q_zero (s : V) : q s 0 = 0 := by simp [q]

lemma q_add (s v w : V) : q s (v + w) =
    q s v + q s w + (v ᵥ* Matrix.J (Fin 2) F) ⬝ᵥ w := by
  rw [symplectic_pairing]
  simp only [q, Pi.add_apply]
  ring

lemma decompose_vector : ∀ v : V, v =
    ((if v i0 = 0 then 0 else e i0) + (if v i1 = 0 then 0 else e i1)) +
    ((if v i2 = 0 then 0 else e i2) + (if v i3 = 0 then 0 else e i3)) := by decide

lemma zero_count : ∀ s : V, Fintype.card {v : V // q s v = 0} = 6 ↔ arf s = 1 := by decide

def swap_vector (i j : Fin 6) : V :=
  v4 (labels i i2 + labels j i2) (labels i i3 + labels j i3)
    (labels i i0 + labels j i0) (labels i i1 + labels j i1)

def transvection (u : V) : Matrix I I F :=
  1 + Matrix.of fun i j => (e i i2 * u i0 + e i i3 * u i1 + e i i0 * u i2 + e i i1 * u i3) * u j

set_option maxHeartbeats 0 in
lemma transvection_mem : ∀ u : V, transvection u * Matrix.J (Fin 2) F *
    (transvection u)ᵀ = Matrix.J (Fin 2) F := by decide

set_option maxHeartbeats 0 in
lemma transvection_act : ∀ (i j k : Fin 6) (l : I),
    q (labels k) (e l ᵥ* transvection (swap_vector i j)) = labels (Equiv.swap i j k) l := by decide

lemma q_comp (a : G) (s : V) (v : V) :
    q s (v ᵥ* a.val) = q (fun i => q s (e i ᵥ* a.val)) v := by
  let t : V := fun i => q s (e i ᵥ* a.val)
  let f : V → F := fun w => q s (w ᵥ* a.val) + q t w
  have hadd (x y : V) : f (x + y) = f x + f y := by
    change q s ((x + y) ᵥ* a.val) + q t (x + y) =
      (q s (x ᵥ* a.val) + q t x) + (q s (y ᵥ* a.val) + q t y)
    rw [Matrix.add_vecMul, q_add, q_add, preserve_pairing]
    linear_combination add_self_f ((x ᵥ* Matrix.J (Fin 2) F) ⬝ᵥ y)
  have he (i : I) : f (e i) = 0 := by
    change q s (e i ᵥ* a.val) + q t (e i) = 0
    rw [q_e]
    exact add_self_f _
  have hz : f 0 = 0 := by simp [f, q_zero]
  have hp (i : I) : f (if v i = 0 then 0 else e i) = 0 := by
    split
    · exact hz
    · exact he i
  have hv : f v = 0 := by
    rw [decompose_vector v]
    simp only [hadd, hp, add_zero]
  have h := congrArg (fun z => z + q t v) hv
  change (q s (v ᵥ* a.val) + q t v) + q t v = 0 + q t v at h
  rwa [add_assoc, add_self_f, add_zero, zero_add] at h

def vecEquiv (a : G) : V ≃ V where
  toFun v := v ᵥ* a.val
  invFun v := v ᵥ* (a⁻¹).val
  left_inv v := by
    change (v ᵥ* a.val) ᵥ* (a⁻¹).val = v
    rw [Matrix.vecMul_vecMul]
    change v ᵥ* (a * a⁻¹ : G).val = v
    rw [mul_inv_cancel]
    exact Matrix.vecMul_one v
  right_inv v := by
    change (v ᵥ* (a⁻¹).val) ᵥ* a.val = v
    rw [Matrix.vecMul_vecMul]
    change v ᵥ* (a⁻¹ * a : G).val = v
    rw [inv_mul_cancel]
    exact Matrix.vecMul_one v

lemma exists_label (a : G) (k : Fin 6) :
    ∃ l : Fin 6, ∀ v : V, q (labels l) v = q (labels k) (v ᵥ* a.val) := by
  let s : V := labels k
  let t : V := fun i => q s (e i ᵥ* a.val)
  have hq (v : V) : q s (v ᵥ* a.val) = q t v := q_comp a s v
  have hs : arf s = 1 := (labels_complete s).2 ⟨k, rfl⟩
  have hcard : Fintype.card {v : V // q t v = 0} =
      Fintype.card {v : V // q s v = 0} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (vecEquiv a)
    intro v
    change q t v = 0 ↔ q s (v ᵥ* a.val) = 0
    rw [hq]
  have ht := (zero_count t).1 (hcard.trans ((zero_count s).2 hs))
  obtain ⟨l, hl⟩ := (labels_complete t).1 ht
  exact ⟨l, fun v => (congrArg (fun z => q z v) hl).trans (hq v).symm⟩

noncomputable def act (a : G) (k : Fin 6) := Classical.choose (exists_label a k)

lemma act_spec (a : G) (k : Fin 6) (v : V) :
    q (labels (act a k)) v = q (labels k) (v ᵥ* a.val) :=
  Classical.choose_spec (exists_label a k) v

lemma label_ext {i j : Fin 6} (h : ∀ l : I, q (labels i) (e l) = q (labels j) (e l)) :
    i = j := by
  apply labels_injective
  funext l
  simpa only [q_e] using h l

lemma act_one (k : Fin 6) : act 1 k = k := by
  apply label_ext
  intro l
  rw [act_spec]
  exact congrArg (q (labels k)) (Matrix.vecMul_one _)

lemma act_mul (a b : G) (k : Fin 6) : act (a * b) k = act a (act b k) := by
  apply label_ext
  intro l
  rw [act_spec, act_spec, act_spec, Matrix.vecMul_vecMul]
  rfl

noncomputable def perm (a : G) : Equiv.Perm (Fin 6) where
  toFun := act a
  invFun := act a⁻¹
  left_inv k := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv k := by rw [← act_mul, mul_inv_cancel, act_one]

noncomputable def hom : G →* Equiv.Perm (Fin 6) where
  toFun := perm
  map_one' := Equiv.ext act_one
  map_mul' a b := Equiv.ext (act_mul a b)

lemma basis_mul (a : Matrix I I F) (i : I) : e i ᵥ* a = a i := by
  funext j
  simp [e, Matrix.vecMul, dotProduct, Pi.single_apply]

lemma hom_injective : Function.Injective hom := by
  intro a b h
  apply Subtype.ext
  ext i j
  have hv : e i ᵥ* a.val = e i ᵥ* b.val := by
    apply vectors_separated
    intro k
    have hk : act a k = act b k := congrArg (fun p : Equiv.Perm (Fin 6) => p k) h
    rw [← act_spec a, ← act_spec b, hk]
  rw [basis_mul, basis_mul] at hv
  exact congrFun hv j

lemma hom_swap (i j : Fin 6) : ∃ a : G, hom a = Equiv.swap i j := by
  let u := swap_vector i j
  let a : G := ⟨transvection u, transvection_mem u⟩
  refine ⟨a, Equiv.ext fun k => ?_⟩
  change act a k = Equiv.swap i j k
  apply label_ext
  intro l
  rw [act_spec, q_e]
  exact transvection_act i j k l

lemma hom_surjective : Function.Surjective hom := by
  intro p
  refine Equiv.Perm.swap_induction_on (motive := fun p => ∃ a : G, hom a = p) p ?_ ?_
  · exact ⟨1, hom.map_one⟩
  · intro p i j _ hp
    obtain ⟨a, ha⟩ := hom_swap i j
    obtain ⟨b, hb⟩ := hp
    exact ⟨a * b, by rw [hom.map_mul, ha, hb]⟩

end Mo187588

theorem OMA.solution : type_of% @OMA.S_mo_187588.main := by
  exact ⟨MulEquiv.ofBijective Mo187588.hom ⟨Mo187588.hom_injective, Mo187588.hom_surjective⟩⟩
