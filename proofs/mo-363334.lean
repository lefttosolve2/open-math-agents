import OMAStatements.S_mo_363334

namespace OMA
namespace S_mo_363334_Proof

open OMA.S_mo_363334

section GroupOps

variable {G : Type*}

lemma g_mul_assoc (M : Group G) (x y z : G) : M.mul (M.mul x y) z = M.mul x (M.mul y z) := by
  let _ : Group G := M; exact mul_assoc x y z

lemma g_one_mul (M : Group G) (x : G) : M.mul M.one x = x := by
  let _ : Group G := M; exact one_mul x

lemma g_mul_one (M : Group G) (x : G) : M.mul x M.one = x := by
  let _ : Group G := M; exact mul_one x

lemma g_inv_mul (M : Group G) (x : G) : M.mul (M.inv x) x = M.one := by
  let _ : Group G := M; exact inv_mul_cancel x

lemma g_mul_inv (M : Group G) (x : G) : M.mul x (M.inv x) = M.one := by
  let _ : Group G := M; exact mul_inv_cancel x

lemma g_inv_inv (M : Group G) (x : G) : M.inv (M.inv x) = x := by
  let _ : Group G := M; exact inv_inv x

lemma g_mul_inv_rev (M : Group G) (x y : G) : M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  let _ : Group G := M; exact mul_inv_rev x y

lemma g_mul_left_cancel (M : Group G) {a b c : G} (h : M.mul a b = M.mul a c) : b = c := by
  let _ : Group G := M; exact mul_left_cancel h

lemma g_mul_right_cancel (M : Group G) {a b c : G} (h : M.mul b a = M.mul c a) : b = c := by
  let _ : Group G := M; exact mul_right_cancel h

lemma g_eq_inv_of_mul_eq_one (M : Group G) {a b : G} (h : M.mul a b = M.one) : b = M.inv a := by
  let _ : Group G := M; exact eq_inv_of_mul_eq_one_right h

lemma g_eq_inv_of_mul_eq_one_left (M : Group G) {a b : G} (h : M.mul a b = M.one) : a = M.inv b := by
  let _ : Group G := M; exact eq_inv_of_mul_eq_one_left h

lemma g_prod_fin2 (M : Group G) (g : Fin 2 → G) :
    (letI : Group G := M; (List.ofFn g).prod) = M.mul (g 0) (g 1) := by
  let _ : Group G := M
  simp [List.ofFn_succ]
  rfl

lemma g_prod_fin3 (M : Group G) (g : Fin 3 → G) :
    (letI : Group G := M; (List.ofFn g).prod) = M.mul (g 0) (M.mul (g 1) (g 2)) := by
  let _ : Group G := M
  simp [List.ofFn_succ]
  rfl

lemma g_cyclic_eq_one (M : Group G) {x y z : G} (h : M.mul x (M.mul y z) = M.one) :
    M.mul y (M.mul z x) = M.one := by
  let _ : Group G := M
  have h1 : x * (y * z) = 1 := h
  have h2 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right h1
  show y * (z * x) = 1
  rw [← mul_assoc, h2, inv_mul_cancel]

lemma g_triple_eq_one_iff (M : Group G) (x y z : G) :
    M.mul x (M.mul y z) = M.one ↔ M.mul x y = M.inv z := by
  let _ : Group G := M
  show x * (y * z) = 1 ↔ x * y = z⁻¹
  rw [← mul_assoc, mul_eq_one_iff_eq_inv]

end GroupOps

section SameF

variable {G : Type} (M₁ M₂ : Group G)
  (hf : ∀ (n : ℕ) (g : Fin n → G), f M₁ n g = f M₂ n g)

include hf

lemma inv_eq (x : G) : M₁.inv x = M₂.inv x := by
  classical
  let g : Fin 2 → G := ![x, M₁.inv x]
  have h1 : 0 < f M₁ 2 g := by
    unfold f
    rw [Finset.card_pos]
    refine ⟨1, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [g_prod_fin2 M₁]
    exact g_mul_inv M₁ x
  rw [hf 2 g] at h1
  unfold f at h1
  rw [Finset.card_pos] at h1
  obtain ⟨σ, hσ⟩ := h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rw [g_prod_fin2 M₂] at hσ
  simp only [Function.comp_apply] at hσ
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = a at hσ h01
  generalize h1' : σ 1 = b at hσ h01
  fin_cases a <;> fin_cases b
  · exact absurd rfl h01
  · exact g_eq_inv_of_mul_eq_one M₂ hσ
  · exact g_eq_inv_of_mul_eq_one_left M₂ hσ
  · exact absurd rfl h01

lemma half_hom (x y : G) :
    M₁.mul x y = M₂.mul x y ∨ M₁.mul x y = M₂.mul y x := by
  classical
  let z := M₁.inv (M₁.mul x y)
  let g : Fin 3 → G := ![x, y, z]
  have h1 : 0 < f M₁ 3 g := by
    unfold f
    rw [Finset.card_pos]
    refine ⟨1, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [g_prod_fin3 M₁]
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← g_mul_assoc M₁]
    exact g_mul_inv M₁ (M₁.mul x y)
  rw [hf 3 g] at h1
  unfold f at h1
  rw [Finset.card_pos] at h1
  obtain ⟨σ, hσ⟩ := h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rw [g_prod_fin3 M₂] at hσ
  simp only [Function.comp_apply] at hσ
  have hinv_z : M₂.inv z = M₁.mul x y := by
    rw [← inv_eq M₁ M₂ hf z]
    exact g_inv_inv M₁ (M₁.mul x y)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = a at hσ h01 h02
  generalize h1' : σ 1 = b at hσ h01 h12
  generalize h2 : σ 2 = c at hσ h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | skip
  · left
    have := (g_triple_eq_one_iff M₂ x y z).1 hσ
    rw [hinv_z] at this
    exact this.symm
  · right
    have hcyc := g_cyclic_eq_one M₂ (g_cyclic_eq_one M₂ hσ)
    have := (g_triple_eq_one_iff M₂ y x z).1 hcyc
    rw [hinv_z] at this
    exact this.symm
  · right
    have := (g_triple_eq_one_iff M₂ y x z).1 hσ
    rw [hinv_z] at this
    exact this.symm
  · left
    have hcyc := g_cyclic_eq_one M₂ (g_cyclic_eq_one M₂ hσ)
    have := (g_triple_eq_one_iff M₂ x y z).1 hcyc
    rw [hinv_z] at this
    exact this.symm
  · left
    have hcyc := g_cyclic_eq_one M₂ hσ
    have := (g_triple_eq_one_iff M₂ x y z).1 hcyc
    rw [hinv_z] at this
    exact this.symm
  · right
    have hcyc := g_cyclic_eq_one M₂ hσ
    have := (g_triple_eq_one_iff M₂ y x z).1 hcyc
    rw [hinv_z] at this
    exact this.symm

lemma comm_iff (x y : G) :
    M₁.mul x y = M₁.mul y x ↔ M₂.mul x y = M₂.mul y x := by
  classical
  constructor
  · intro hcomm
    let z := M₁.inv (M₁.mul x y)
    let g : Fin 3 → G := ![x, y, z]
    have hxyz : M₁.mul x (M₁.mul y z) = M₁.one := by
      rw [← g_mul_assoc M₁]
      exact g_mul_inv M₁ (M₁.mul x y)
    have hyxz : M₁.mul y (M₁.mul x z) = M₁.one := by
      rw [← g_mul_assoc M₁, ← hcomm]
      exact g_mul_inv M₁ (M₁.mul x y)
    have hall₁ : ∀ σ : Equiv.Perm (Fin 3),
        (letI : Group G := M₁; (List.ofFn (g ∘ σ)).prod = 1) := by
      intro σ
      show (letI : Group G := M₁; (List.ofFn (g ∘ σ)).prod) = M₁.one
      rw [g_prod_fin3 M₁]
      simp only [Function.comp_apply]
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
      have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
      generalize h0 : σ 0 = a at h01 h02
      generalize h1' : σ 1 = b at h01 h12
      generalize h2 : σ 2 = c at h02 h12
      fin_cases a <;> fin_cases b <;> fin_cases c
      all_goals
        first
        | exact absurd rfl h01
        | exact absurd rfl h02
        | exact absurd rfl h12
        | skip
      · exact hxyz
      · exact g_cyclic_eq_one M₁ hyxz
      · exact hyxz
      · exact g_cyclic_eq_one M₁ hxyz
      · exact g_cyclic_eq_one M₁ (g_cyclic_eq_one M₁ hxyz)
      · exact g_cyclic_eq_one M₁ (g_cyclic_eq_one M₁ hyxz)
    have hcard₁ : f M₁ 3 g = Fintype.card (Equiv.Perm (Fin 3)) := by
      unfold f
      have hfilt1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
          (letI : Group G := M₁; (List.ofFn (g ∘ σ)).prod = 1)) = Finset.univ :=
        Finset.filter_true_of_mem (fun σ _ => hall₁ σ)
      rw [hfilt1, Finset.card_univ]
    rw [hf 3 g] at hcard₁
    unfold f at hcard₁
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
        (letI : Group G := M₂; (List.ofFn (g ∘ σ)).prod = 1)) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard₁
    have hmem : ∀ σ : Equiv.Perm (Fin 3),
        (letI : Group G := M₂; (List.ofFn (g ∘ σ)).prod) = M₂.one := by
      intro σ
      have : σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
          (letI : Group G := M₂; (List.ofFn (g ∘ σ)).prod = 1)) := by
        rw [hfilt]; exact Finset.mem_univ σ
      exact (Finset.mem_filter.1 this).2
    have h_id := hmem 1
    rw [g_prod_fin3 M₂] at h_id
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h_id
    have h_sw := hmem (Equiv.swap 0 1)
    rw [g_prod_fin3 M₂] at h_sw
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide),
      g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h_sw
    have h1 := (g_triple_eq_one_iff M₂ x y z).1 h_id
    have h2 := (g_triple_eq_one_iff M₂ y x z).1 h_sw
    rw [h1, h2]
  · intro hcomm
    rcases half_hom M₁ M₂ hf x y with h1 | h1 <;>
    rcases half_hom M₁ M₂ hf y x with h2 | h2
    · rw [h1, h2, hcomm]
    · rw [h1, h2]
    · rw [h1, h2]
    · rw [h1, h2, hcomm]

lemma mul_eq_of_comm {x y : G} (h : M₂.mul x y = M₂.mul y x) : M₁.mul x y = M₂.mul x y := by
  rcases half_hom M₁ M₂ hf x y with h1 | h1
  · exact h1
  · rw [h1, h]

lemma symm_hom {x y : G} (h : M₁.mul x y = M₂.mul x y) : M₁.mul y x = M₂.mul y x := by
  by_cases hc : M₂.mul x y = M₂.mul y x
  · exact mul_eq_of_comm M₁ M₂ hf hc.symm
  · have hc1 : M₁.mul x y ≠ M₁.mul y x := mt (comm_iff M₁ M₂ hf x y).1 hc
    rcases half_hom M₁ M₂ hf y x with h1 | h1
    · exact h1
    · exfalso; exact hc1 (h.trans h1.symm)

lemma symm_antihom {x y : G} (h : M₁.mul x y = M₂.mul y x) : M₁.mul y x = M₂.mul x y := by
  by_cases hc : M₂.mul x y = M₂.mul y x
  · rw [hc]; exact mul_eq_of_comm M₁ M₂ hf hc.symm
  · have hc1 : M₁.mul x y ≠ M₁.mul y x := mt (comm_iff M₁ M₂ hf x y).1 hc
    rcases half_hom M₁ M₂ hf y x with h1 | h1
    · exfalso; exact hc1 (h.trans h1.symm)
    · exact h1

lemma split_triple_eq {a b c : G}
    (hab : M₁.mul a b = M₂.mul a b) (hnc_ab : M₂.mul a b ≠ M₂.mul b a)
    (hac : M₁.mul a c = M₂.mul c a) (hnc_ac : M₂.mul a c ≠ M₂.mul c a) :
    M₂.mul (M₂.mul b a) c = M₂.mul (M₂.mul c a) b := by
  have hba : M₁.mul b a = M₂.mul b a := symm_hom M₁ M₂ hf hab
  have hca : M₁.mul c a = M₂.mul a c := symm_antihom M₁ M₂ hf hac
  have hassoc3 : M₁.mul (M₁.mul b a) c = M₁.mul b (M₁.mul a c) := g_mul_assoc M₁ b a c
  rw [hba, hac] at hassoc3
  rcases half_hom M₁ M₂ hf (M₂.mul b a) c with hl | hl <;>
  rcases half_hom M₁ M₂ hf b (M₂.mul c a) with hr | hr
  · exfalso
    have heq : M₂.mul (M₂.mul b a) c = M₂.mul b (M₂.mul c a) := hl.symm.trans (hassoc3.trans hr)
    rw [g_mul_assoc M₂] at heq
    exact hnc_ac (g_mul_left_cancel M₂ heq)
  · exact hl.symm.trans (hassoc3.trans hr)
  · have heq : M₂.mul c (M₂.mul b a) = M₂.mul b (M₂.mul c a) := hl.symm.trans (hassoc3.trans hr)
    rw [← g_mul_assoc M₂, ← g_mul_assoc M₂] at heq
    have hbc_comm : M₂.mul c b = M₂.mul b c := g_mul_right_cancel M₂ heq
    have hbc₁ : M₁.mul b c = M₂.mul b c := mul_eq_of_comm M₁ M₂ hf hbc_comm.symm
    have hassoc1 : M₁.mul (M₁.mul a b) c = M₁.mul a (M₁.mul b c) := g_mul_assoc M₁ a b c
    rw [hab, hbc₁] at hassoc1
    have habc : M₁.mul (M₂.mul a b) c = M₂.mul (M₂.mul a b) c := by
      rcases half_hom M₁ M₂ hf (M₂.mul a b) c with h1l | h1l
      · exact h1l
      · rcases half_hom M₁ M₂ hf a (M₂.mul b c) with h1r | h1r
        · rw [hassoc1, h1r, ← g_mul_assoc M₂]
        · exfalso
          have hbad : M₂.mul c (M₂.mul a b) = M₂.mul (M₂.mul b c) a :=
            h1l.symm.trans (hassoc1.trans h1r)
          rw [← hbc_comm, g_mul_assoc M₂] at hbad
          exact hnc_ab (g_mul_left_cancel M₂ hbad)
    have hcab : M₁.mul c (M₂.mul a b) = M₂.mul c (M₂.mul a b) := symm_hom M₁ M₂ hf habc
    have hassoc2 : M₁.mul (M₁.mul c a) b = M₁.mul c (M₁.mul a b) := g_mul_assoc M₁ c a b
    rw [hca, hab, hcab] at hassoc2
    rcases half_hom M₁ M₂ hf (M₂.mul a c) b with h2l | h2l
    · exfalso
      have hbad : M₂.mul (M₂.mul a c) b = M₂.mul c (M₂.mul a b) := h2l.symm.trans hassoc2
      rw [← g_mul_assoc M₂] at hbad
      exact hnc_ac (g_mul_right_cancel M₂ hbad)
    · have hgood : M₂.mul b (M₂.mul a c) = M₂.mul c (M₂.mul a b) := h2l.symm.trans hassoc2
      rw [← g_mul_assoc M₂, ← g_mul_assoc M₂] at hgood
      exact hgood
  · exfalso
    have heq : M₂.mul c (M₂.mul b a) = M₂.mul (M₂.mul c a) b := hl.symm.trans (hassoc3.trans hr)
    rw [g_mul_assoc M₂] at heq
    exact hnc_ab (g_mul_left_cancel M₂ heq).symm

lemma no_split (a b c : G)
    (hab : M₁.mul a b = M₂.mul a b) (hnc_ab : M₂.mul a b ≠ M₂.mul b a)
    (hac : M₁.mul a c = M₂.mul c a) (hnc_ac : M₂.mul a c ≠ M₂.mul c a) : False := by
  have h1 : M₂.mul (M₂.mul b a) c = M₂.mul (M₂.mul c a) b :=
    split_triple_eq M₁ M₂ hf hab hnc_ab hac hnc_ac
  let u := M₂.mul a b
  have hnc_au : M₂.mul a u ≠ M₂.mul u a := by
    intro hc
    apply hnc_ab
    change M₂.mul a (M₂.mul a b) = M₂.mul (M₂.mul a b) a at hc
    rw [g_mul_assoc M₂] at hc
    exact g_mul_left_cancel M₂ hc
  have hau : M₁.mul a u = M₂.mul a u := by
    have haa : M₁.mul a a = M₂.mul a a := mul_eq_of_comm M₁ M₂ hf rfl
    have hassoc : M₁.mul a (M₁.mul a b) = M₁.mul (M₁.mul a a) b := (g_mul_assoc M₁ a a b).symm
    rw [hab, haa] at hassoc
    rcases half_hom M₁ M₂ hf a u with hl | hl
    · exact hl
    · exfalso
      rcases half_hom M₁ M₂ hf (M₂.mul a a) b with hr | hr
      · have heq : M₂.mul u a = M₂.mul (M₂.mul a a) b := hl.symm.trans (hassoc.trans hr)
        change M₂.mul (M₂.mul a b) a = M₂.mul (M₂.mul a a) b at heq
        rw [g_mul_assoc M₂, g_mul_assoc M₂] at heq
        exact hnc_ab (g_mul_left_cancel M₂ heq).symm
      · have heq : M₂.mul u a = M₂.mul b (M₂.mul a a) := hl.symm.trans (hassoc.trans hr)
        change M₂.mul (M₂.mul a b) a = M₂.mul b (M₂.mul a a) at heq
        rw [← g_mul_assoc M₂] at heq
        exact hnc_ab (g_mul_right_cancel M₂ heq)
  have h2 : M₂.mul (M₂.mul u a) c = M₂.mul (M₂.mul c a) u :=
    split_triple_eq M₁ M₂ hf hau hnc_au hac hnc_ac
  apply hnc_ac
  let _ : Group G := M₂
  have h1' : (b * a) * c = (c * a) * b := h1
  have h2' : ((a * b) * a) * c = (c * a) * (a * b) := h2
  show a * c = c * a
  have h3 : (a * c) * (a * b) = (c * a) * (a * b) := by
    calc (a * c) * (a * b) = a * ((c * a) * b) := by group
      _ = a * ((b * a) * c) := by rw [← h1']
      _ = ((a * b) * a) * c := by group
      _ = (c * a) * (a * b) := h2'
  exact mul_right_cancel h3

lemma all_hom_or_all_antihom :
    (∀ x y : G, M₁.mul x y = M₂.mul x y) ∨ (∀ x y : G, M₁.mul x y = M₂.mul y x) := by
  let H : Set G := { a | ∀ x, M₁.mul a x = M₂.mul a x }
  let K : Set G := { a | ∀ x, M₁.mul a x = M₂.mul x a }
  have hunion : ∀ a : G, a ∈ H ∨ a ∈ K := by
    intro a
    by_contra hneither
    push Not at hneither
    obtain ⟨hnotH, hnotK⟩ := hneither
    simp only [H, K, Set.mem_setOf_eq, not_forall] at hnotH hnotK
    obtain ⟨c, hc⟩ := hnotH
    obtain ⟨b, hb⟩ := hnotK
    have hab : M₁.mul a b = M₂.mul a b := (half_hom M₁ M₂ hf a b).resolve_right hb
    have hnc_ab : M₂.mul a b ≠ M₂.mul b a := fun h => hb (hab.trans h)
    have hac : M₁.mul a c = M₂.mul c a := (half_hom M₁ M₂ hf a c).resolve_left hc
    have hnc_ac : M₂.mul a c ≠ M₂.mul c a := fun h => hc (hac.trans h.symm)
    exact no_split M₁ M₂ hf a b c hab hnc_ab hac hnc_ac
  have hH_mul : ∀ {a b : G}, a ∈ H → b ∈ H → M₁.mul a b ∈ H := by
    intro a b ha hb x
    calc M₁.mul (M₁.mul a b) x = M₁.mul a (M₁.mul b x) := g_mul_assoc M₁ a b x
      _ = M₁.mul a (M₂.mul b x) := by rw [hb x]
      _ = M₂.mul a (M₂.mul b x) := ha (M₂.mul b x)
      _ = M₂.mul (M₂.mul a b) x := (g_mul_assoc M₂ a b x).symm
      _ = M₂.mul (M₁.mul a b) x := by rw [ha b]
  have hH_inv : ∀ {a : G}, a ∈ H → M₁.inv a ∈ H := by
    intro a ha x
    have h1 : M₁.mul a (M₂.inv x) = M₂.mul a (M₂.inv x) := ha (M₂.inv x)
    have h2 : M₁.mul x (M₁.inv a) = M₂.mul x (M₁.inv a) := by
      have hi : M₁.inv (M₁.mul a (M₂.inv x)) = M₂.inv (M₂.mul a (M₂.inv x)) := by
        rw [h1]; exact inv_eq M₁ M₂ hf _
      rw [g_mul_inv_rev M₁, g_mul_inv_rev M₂, g_inv_inv M₂, ← inv_eq M₁ M₂ hf x,
        g_inv_inv M₁, ← inv_eq M₁ M₂ hf a] at hi
      exact hi
    exact symm_hom M₁ M₂ hf h2
  have hK_mul : ∀ {a b : G}, a ∈ K → b ∈ K → M₁.mul a b ∈ K := by
    intro a b ha hb x
    calc M₁.mul (M₁.mul a b) x = M₁.mul a (M₁.mul b x) := g_mul_assoc M₁ a b x
      _ = M₁.mul a (M₂.mul x b) := by rw [hb x]
      _ = M₂.mul (M₂.mul x b) a := ha (M₂.mul x b)
      _ = M₂.mul x (M₂.mul b a) := g_mul_assoc M₂ x b a
      _ = M₂.mul x (M₁.mul a b) := by rw [ha b]
  have hK_inv : ∀ {a : G}, a ∈ K → M₁.inv a ∈ K := by
    intro a ha x
    have h1 : M₁.mul a (M₂.inv x) = M₂.mul (M₂.inv x) a := ha (M₂.inv x)
    have h2 : M₁.mul x (M₁.inv a) = M₂.mul (M₁.inv a) x := by
      have hi : M₁.inv (M₁.mul a (M₂.inv x)) = M₂.inv (M₂.mul (M₂.inv x) a) := by
        rw [h1]; exact inv_eq M₁ M₂ hf _
      rw [g_mul_inv_rev M₁, g_mul_inv_rev M₂, g_inv_inv M₂, ← inv_eq M₁ M₂ hf x,
        g_inv_inv M₁, ← inv_eq M₁ M₂ hf a] at hi
      exact hi
    exact symm_antihom M₁ M₂ hf h2
  by_cases hH : ∀ a : G, a ∈ H
  · exact Or.inl (fun x y => hH x y)
  · by_cases hK : ∀ a : G, a ∈ K
    · exact Or.inr (fun x y => hK x y)
    · exfalso
      push Not at hH hK
      obtain ⟨b, hb_notH⟩ := hH
      obtain ⟨a, ha_notK⟩ := hK
      have haH : a ∈ H := (hunion a).resolve_right ha_notK
      have hbK : b ∈ K := (hunion b).resolve_left hb_notH
      rcases hunion (M₁.mul a b) with habH | habK
      · apply hb_notH
        have := hH_mul (hH_inv haH) habH
        rwa [← g_mul_assoc M₁, g_inv_mul M₁, g_one_mul M₁] at this
      · apply ha_notK
        have := hK_mul habK (hK_inv hbK)
        rwa [g_mul_assoc M₁, g_mul_inv M₁, g_mul_one M₁] at this

end SameF

end S_mo_363334_Proof
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_363334.main := by
  intro G M₁ M₂ hf
  rcases OMA.S_mo_363334_Proof.all_hom_or_all_antihom M₁ M₂ hf with hhom | hanti
  · exact ⟨@MulEquiv.mk G G M₁.toMul M₂.toMul (Equiv.refl G) (fun x y => hhom x y)⟩
  · exact ⟨@MulEquiv.mk G G M₁.toMul M₂.toMul
      { toFun := M₁.inv
        invFun := M₁.inv
        left_inv := fun x => OMA.S_mo_363334_Proof.g_inv_inv M₁ x
        right_inv := fun x => OMA.S_mo_363334_Proof.g_inv_inv M₁ x }
      (fun x y => by
        show M₁.inv (M₁.mul x y) = M₂.mul (M₁.inv x) (M₁.inv y)
        rw [hanti x y, OMA.S_mo_363334_Proof.inv_eq M₁ M₂ hf (M₂.mul y x),
          OMA.S_mo_363334_Proof.g_mul_inv_rev M₂ y x,
          OMA.S_mo_363334_Proof.inv_eq M₁ M₂ hf x,
          OMA.S_mo_363334_Proof.inv_eq M₁ M₂ hf y])⟩
