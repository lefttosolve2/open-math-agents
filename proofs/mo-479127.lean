import OMAStatements.S_mo_479127

-- Problem: Combinatorial problem in $G(54,\, 5)$
-- Upstream: formal-conjectures statements/mo-479127.lean:0 (declaration OMA.S_mo_479127.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_479127_proof

open OMA.S_mo_479127

private def mk (a b : K) (s : Kˣ) (k : K) : G :=
  ⟨Multiplicative.ofAdd (a, b), (s, Multiplicative.ofAdd k)⟩

private lemma mk_surj (g : G) : ∃ a b s k, g = mk a b s k := by
  rcases g with ⟨v, ⟨s, k⟩⟩
  exact ⟨v.toAdd.1, v.toAdd.2, s, k.toAdd, rfl⟩

private lemma mk_eq_iff (a₁ b₁ : K) (s₁ : Kˣ) (k₁ : K) (a₂ b₂ : K) (s₂ : Kˣ) (k₂ : K) :
    mk a₁ b₁ s₁ k₁ = mk a₂ b₂ s₂ k₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ s₁ = s₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    have hv := congrArg SemidirectProduct.left h
    have hc := congrArg SemidirectProduct.right h
    have hv' : (a₁, b₁) = (a₂, b₂) := hv
    have hs : s₁ = s₂ := congrArg Prod.fst hc
    have hk : k₁ = k₂ := congrArg Prod.snd hc
    exact ⟨congrArg Prod.fst hv', congrArg Prod.snd hv', hs, hk⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private lemma mk_one : mk 0 0 1 0 = 1 := rfl

private lemma mk_eq_one_iff (a b : K) (s : Kˣ) (k : K) :
    mk a b s k = 1 ↔ a = 0 ∧ b = 0 ∧ s = 1 ∧ k = 0 := by
  simpa [mk_one] using mk_eq_iff a b s k 0 0 1 0

private lemma units_zmod3_cases (s : Kˣ) : s = 1 ∨ s = -1 := by
  decide +revert

private lemma zmod3_nonzero_cases (x : K) (hx : x ≠ 0) : x = 1 ∨ x = -1 := by
  revert hx
  decide +revert

private lemma zmod3_neg_two : (-1 - 1 : K) = 1 := by
  decide

private lemma zmod3_neg_neg_two : (-((-1 : K) - 1) : K) = -1 := by
  decide

private lemma mk_mul (a₁ b₁ : K) (s₁ : Kˣ) (k₁ : K) (a₂ b₂ : K) (s₂ : Kˣ) (k₂ : K) :
    mk a₁ b₁ s₁ k₁ * mk a₂ b₂ s₂ k₂ =
      mk (a₁ + (s₁ : K) * a₂) (b₁ + (s₁ : K) * (b₂ + k₁ * a₂)) (s₁ * s₂) (k₁ + k₂) := by
  ext
  · rfl
  · rfl
  · simp [mk]
  · rfl

private lemma mk_inv (a b : K) (s : Kˣ) (k : K) :
    (mk a b s k)⁻¹ = mk (-((s⁻¹ : Kˣ) : K) * a) (-((s⁻¹ : Kˣ) : K) * (b - k * a)) s⁻¹ (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mk_mul]
  have hs : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have ha : a + (s : K) * (-((s⁻¹ : Kˣ) : K) * a) = 0 := by
    calc
      a + (s : K) * (-((s⁻¹ : Kˣ) : K) * a) = a - ((s : K) * ((s⁻¹ : Kˣ) : K)) * a := by ring
      _ = 0 := by rw [hs]; ring
  have hb : b + (s : K) * (-((s⁻¹ : Kˣ) : K) * (b - k * a) + k * (-((s⁻¹ : Kˣ) : K) * a)) = 0 := by
    calc
      b + (s : K) * (-((s⁻¹ : Kˣ) : K) * (b - k * a) + k * (-((s⁻¹ : Kˣ) : K) * a))
          = b - ((s : K) * ((s⁻¹ : Kˣ) : K)) * (b - k * a) - ((s : K) * ((s⁻¹ : Kˣ) : K)) * (k * a) := by ring
      _ = 0 := by rw [hs]; ring
  rw [ha, hb, mul_inv_cancel, add_neg_cancel]
  rfl

private lemma mk_one_inv (a b : K) : (mk a b 1 0)⁻¹ = mk (-a) (-b) 1 0 := by
  rw [mk_inv]
  simp [mk]

private lemma mk_one_k_inv (b k : K) : (mk 0 b 1 k)⁻¹ = mk 0 (-b) 1 (-k) := by
  rw [mk_inv]
  simp [mk]

private lemma comm_mk (a₁ b₁ : K) (s₁ : Kˣ) (k₁ : K) (a₂ b₂ : K) (s₂ : Kˣ) (k₂ : K) :
    comm (mk a₁ b₁ s₁ k₁) (mk a₂ b₂ s₂ k₂) =
      mk (((s₁ : K) - 1) * a₂ - ((s₂ : K) - 1) * a₁)
         (((s₁ : K) - 1) * b₂ - ((s₂ : K) - 1) * b₁ + (s₁ : K) * k₁ * a₂ - (s₂ : K) * k₂ * a₁)
         1 0 := by
  unfold S_mo_479127.comm
  rw [mk_mul, mk_inv, mk_inv, mk_mul, mk_mul]
  rw [mk_eq_iff]
  rcases units_zmod3_cases s₁ with rfl | rfl <;> rcases units_zmod3_cases s₂ with rfl | rfl
  all_goals
    refine ⟨?_, ?_, by simp, by ring⟩
    all_goals (simp; try ring)

private lemma comm_eq_one_iff (a₁ b₁ : K) (s₁ : Kˣ) (k₁ : K) (a₂ b₂ : K) (s₂ : Kˣ) (k₂ : K) :
    comm (mk a₁ b₁ s₁ k₁) (mk a₂ b₂ s₂ k₂) = 1 ↔
      ((s₁ : K) - 1) * a₂ - ((s₂ : K) - 1) * a₁ = 0 ∧
      ((s₁ : K) - 1) * b₂ - ((s₂ : K) - 1) * b₁ + (s₁ : K) * k₁ * a₂ - (s₂ : K) * k₂ * a₁ = 0 := by
  rw [comm_mk, mk_eq_one_iff]
  tauto

private lemma comm_eq_one_iff_mul (x y : G) : comm x y = 1 ↔ x * y = y * x := by
  unfold S_mo_479127.comm
  constructor
  · intro h
    calc
      x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [h]
      _ = y * x := one_mul _
  · intro h
    calc
      x * y * x⁻¹ * y⁻¹ = (y * x) * x⁻¹ * y⁻¹ := by rw [h]
      _ = 1 := by group

private lemma comm_symm_one {x y : G} (h : comm x y = 1) : comm y x = 1 := by
  rw [comm_eq_one_iff_mul] at h ⊢
  exact h.symm

private lemma comm_inv_one {x y : G} (h : comm x y = 1) : comm x y⁻¹ = 1 := by
  rw [comm_eq_one_iff_mul] at h ⊢
  calc
    x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
    _ = y⁻¹ * (x * y) * y⁻¹ := by rw [h]
    _ = y⁻¹ * x := by group

private lemma centralizer_of_neg_one_abelian
    (a b k a₁ b₁ : K) (s₁ : Kˣ) (k₁ : K) (a₂ b₂ : K) (s₂ : Kˣ) (k₂ : K)
    (h1 : comm (mk a b (-1) k) (mk a₁ b₁ s₁ k₁) = 1)
    (h2 : comm (mk a b (-1) k) (mk a₂ b₂ s₂ k₂) = 1) :
    comm (mk a₁ b₁ s₁ k₁) (mk a₂ b₂ s₂ k₂) = 1 := by
  rw [comm_eq_one_iff] at h1 h2 ⊢
  rcases h1 with ⟨ha1, hb1⟩
  rcases h2 with ⟨ha2, hb2⟩
  simp only [Units.val_neg, Units.val_one] at ha1 hb1 ha2 hb2
  rw [zmod3_neg_two] at ha1 hb1 ha2 hb2
  have ha1' : a₁ = ((s₁ : K) - 1) * a := by linear_combination ha1
  have ha2' : a₂ = ((s₂ : K) - 1) * a := by linear_combination ha2
  have hb1' : b₁ = ((s₁ : K) - 1) * b + k * a₁ + (s₁ : K) * k₁ * a := by linear_combination hb1
  have hb2' : b₂ = ((s₂ : K) - 1) * b + k * a₂ + (s₂ : K) * k₂ * a := by linear_combination hb2
  constructor
  · rw [ha1', ha2']; ring
  · rw [hb1', hb2', ha1', ha2']; ring

private lemma centralizer_pair_order_3_k_zero
    (b a' b' : K) (k' : K) (a₁ b₁ : K) (s₁ : Kˣ) (k₁ : K) (a₂ b₂ : K) (s₂ : Kˣ) (k₂ : K)
    (hb : b ≠ 0)
    (hgh : comm (mk a₁ b₁ s₁ k₁) (mk a₂ b₂ s₂ k₂) ≠ 1)
    (hxg : comm (mk 0 b 1 0) (mk a₁ b₁ s₁ k₁) = 1)
    (hxh : comm (mk 0 b 1 0) (mk a₂ b₂ s₂ k₂) = 1)
    (hyg : comm (mk a' b' 1 k') (mk a₁ b₁ s₁ k₁) = 1)
    (hyh : comm (mk a' b' 1 k') (mk a₂ b₂ s₂ k₂) = 1)
    (hy : mk a' b' 1 k' ≠ 1) :
    mk a' b' 1 k' = mk 0 b 1 0 ∨ mk a' b' 1 k' = (mk 0 b 1 0)⁻¹ := by
  rw [comm_eq_one_iff] at hxg hxh hyg hyh
  simp only [Units.val_one, sub_self, zero_mul, zero_sub, mul_zero, add_zero] at hxg hxh hyg hyh
  have hs1 : s₁ = 1 := by
    rcases units_zmod3_cases s₁ with rfl | rfl
    · rfl
    · exfalso
      have h0 := hxg.2
      simp only [Units.val_neg, Units.val_one] at h0
      rw [zmod3_neg_two] at h0
      exact hb (by linear_combination -h0)
  have hs2 : s₂ = 1 := by
    rcases units_zmod3_cases s₂ with rfl | rfl
    · rfl
    · exfalso
      have h0 := hxh.2
      simp only [Units.val_neg, Units.val_one] at h0
      rw [zmod3_neg_two] at h0
      exact hb (by linear_combination -h0)
  subst hs1; subst hs2
  simp only [Units.val_one, sub_self, zero_mul, neg_zero, one_mul] at hyg hyh
  have hne : k₁ * a₂ - k₂ * a₁ ≠ 0 := by
    intro h0
    apply hgh
    rw [comm_eq_one_iff]
    simp only [Units.val_one, sub_self, zero_mul, one_mul]
    exact ⟨trivial, by simpa using h0⟩
  have hk' : k' = 0 := by
    by_contra hk'0
    have h0 : k' * (k₁ * a₂ - k₂ * a₁) = 0 := by
      have e1 : k' * a₁ - k₁ * a' = 0 := by linear_combination hyg.2
      have e2 : k' * a₂ - k₂ * a' = 0 := by linear_combination hyh.2
      calc
        k' * (k₁ * a₂ - k₂ * a₁) = k₁ * (k' * a₂ - k₂ * a') - k₂ * (k' * a₁ - k₁ * a') := by ring
        _ = 0 := by rw [e1, e2]; ring
    rcases mul_eq_zero.mp h0 with h | h
    · exact hk'0 h
    · exact hne h
  subst hk'
  have ha' : a' = 0 := by
    have e1 : k₁ * a' = 0 := by linear_combination -hyg.2
    have e2 : k₂ * a' = 0 := by linear_combination -hyh.2
    by_contra ha'0
    have hk1 : k₁ = 0 := (mul_eq_zero.mp e1).resolve_right ha'0
    have hk2 : k₂ = 0 := (mul_eq_zero.mp e2).resolve_right ha'0
    exact hne (by rw [hk1, hk2]; ring)
  subst ha'
  have hb' : b' ≠ 0 := by
    intro hb'0
    apply hy
    rw [hb'0]
    rfl
  rw [mk_one_inv]
  rcases zmod3_nonzero_cases b hb with rfl | rfl <;>
    rcases zmod3_nonzero_cases b' hb' with rfl | rfl
  · left; rfl
  · right; rfl
  · right; rfl
  · left; rfl

private lemma centralizer_pair_order_3_neg_s1
    (a b k a' b' k' : K) (a₁ b₁ k₁ : K)
    (hk : k ≠ 0)
    (hxg : comm (mk a b 1 k) (mk a₁ b₁ (-1) k₁) = 1)
    (hyg : comm (mk a' b' 1 k') (mk a₁ b₁ (-1) k₁) = 1)
    (hy : mk a' b' 1 k' ≠ 1) :
    mk a' b' 1 k' = mk a b 1 k ∨ mk a' b' 1 k' = (mk a b 1 k)⁻¹ := by
  rw [comm_eq_one_iff] at hxg hyg
  simp only [Units.val_one, Units.val_neg, sub_self, zero_mul, zero_sub] at hxg hyg
  rw [zmod3_neg_two] at hxg hyg
  have ha : a = 0 := by linear_combination -hxg.1
  have ha' : a' = 0 := by linear_combination -hyg.1
  subst ha; subst ha'
  have hb : -b + k * a₁ = 0 := by linear_combination hxg.2
  have hb' : -b' + k' * a₁ = 0 := by linear_combination hyg.2
  have hk' : k' ≠ 0 := by
    intro hk'0
    subst hk'0
    have hb'0 : b' = 0 := by linear_combination -hb'
    apply hy
    rw [hb'0]
    rfl
  rw [mk_one_k_inv]
  rcases zmod3_nonzero_cases k hk with rfl | rfl <;>
    rcases zmod3_nonzero_cases k' hk' with rfl | rfl
  · left; congr 1; linear_combination hb - hb'
  · right; congr 1; linear_combination -hb - hb'
  · right; congr 1; linear_combination -hb - hb'
  · left; congr 1; linear_combination hb - hb'

private lemma centralizer_pair_order_3
    (g h x y : G)
    (hgh : comm g h ≠ 1)
    (hxg : comm x g = 1) (hxh : comm x h = 1)
    (hyg : comm y g = 1) (hyh : comm y h = 1)
    (hx : x ≠ 1) (hy : y ≠ 1) :
    y = x ∨ y = x⁻¹ := by
  rcases mk_surj g with ⟨a₁, b₁, s₁, k₁, rfl⟩
  rcases mk_surj h with ⟨a₂, b₂, s₂, k₂, rfl⟩
  rcases mk_surj x with ⟨a, b, s, k, rfl⟩
  rcases mk_surj y with ⟨a', b', s', k', rfl⟩
  have hs : s = 1 := by
    rcases units_zmod3_cases s with rfl | rfl
    · rfl
    · exact absurd (centralizer_of_neg_one_abelian a b k a₁ b₁ s₁ k₁ a₂ b₂ s₂ k₂ hxg hxh) hgh
  have hs' : s' = 1 := by
    rcases units_zmod3_cases s' with rfl | rfl
    · rfl
    · exact absurd (centralizer_of_neg_one_abelian a' b' k' a₁ b₁ s₁ k₁ a₂ b₂ s₂ k₂ hyg hyh) hgh
  subst hs; subst hs'
  by_cases hk : k = 0
  · subst hk
    have ha : a = 0 := by
      rw [comm_eq_one_iff] at hxg hxh
      simp only [Units.val_one, sub_self, zero_mul, zero_sub, mul_zero, add_zero] at hxg hxh
      by_contra ha0
      have hs1 : s₁ = 1 := by
        rcases units_zmod3_cases s₁ with rfl | rfl
        · rfl
        · exfalso
          have h0 := hxg.1
          simp only [Units.val_neg, Units.val_one] at h0
          rw [zmod3_neg_two] at h0
          exact ha0 (by linear_combination -h0)
      have hs2 : s₂ = 1 := by
        rcases units_zmod3_cases s₂ with rfl | rfl
        · rfl
        · exfalso
          have h0 := hxh.1
          simp only [Units.val_neg, Units.val_one] at h0
          rw [zmod3_neg_two] at h0
          exact ha0 (by linear_combination -h0)
      subst hs1; subst hs2
      simp only [Units.val_one, sub_self, zero_mul, neg_zero, one_mul] at hxg hxh
      have hk1 : k₁ = 0 := (mul_eq_zero.mp (by linear_combination -hxg.2)).resolve_right ha0
      have hk2 : k₂ = 0 := (mul_eq_zero.mp (by linear_combination -hxh.2)).resolve_right ha0
      apply hgh
      rw [comm_eq_one_iff]
      simp [hk1, hk2]
    subst ha
    have hb : b ≠ 0 := by
      intro hb0
      apply hx
      rw [hb0]
      rfl
    exact centralizer_pair_order_3_k_zero b a' b' k' a₁ b₁ s₁ k₁ a₂ b₂ s₂ k₂ hb hgh hxg hxh hyg hyh hy
  · have hs12 : s₁ = -1 ∨ s₂ = -1 := by
      by_contra hnot
      push Not at hnot
      have hs1 : s₁ = 1 := (units_zmod3_cases s₁).resolve_right hnot.1
      have hs2 : s₂ = 1 := (units_zmod3_cases s₂).resolve_right hnot.2
      subst hs1; subst hs2
      rw [comm_eq_one_iff] at hxg hxh
      simp only [Units.val_one, sub_self, zero_mul, one_mul] at hxg hxh
      have h0 : k * (k₁ * a₂ - k₂ * a₁) = 0 := by
        linear_combination k₁ * hxh.2 - k₂ * hxg.2
      have hne : k₁ * a₂ - k₂ * a₁ = 0 := (mul_eq_zero.mp h0).resolve_left hk
      apply hgh
      rw [comm_eq_one_iff]
      simp [hne]
    rcases hs12 with rfl | rfl
    · exact centralizer_pair_order_3_neg_s1 a b k a' b' k' a₁ b₁ k₁ hk hxg hyg hy
    · exact centralizer_pair_order_3_neg_s1 a b k a' b' k' a₂ b₂ k₂ hk hxh hyh hy

private lemma comm_r11_t11_ne_one
    (r11 t11 r21 t21 z : G)
    (hr11 : r11 ≠ 1) (hz : z ≠ 1)
    (h1 : comm r11 r21 = 1)
    (h2 : comm r11 t21 = z⁻¹)
    (h3 : comm r11 z = comm r21⁻¹ z)
    (h4 : comm t11 r21 = t21⁻¹ * z * t21)
    (h5 : comm t11 t21 = comm t21⁻¹ z)
    (h6 : comm t11 z = comm t21⁻¹ z) :
    comm r11 t11 ≠ 1 := by
  intro hr11_t11
  have ht11_z_eq : t11 * z * t11⁻¹ = t21⁻¹ * z * t21 := by
    have h6' := congrArg (fun x => x * z) h6
    unfold S_mo_479127.comm at h6'
    simpa using h6'
  have hr11_comm_t11 : r11 * t11 = t11 * r11 := (comm_eq_one_iff_mul _ _).mp hr11_t11
  have hr11_comm_r21 : r11 * r21 = r21 * r11 := (comm_eq_one_iff_mul _ _).mp h1
  have hr11_comm_h4 : r11 * comm t11 r21 = comm t11 r21 * r11 := by
    unfold S_mo_479127.comm
    calc
      r11 * (t11 * r21 * t11⁻¹ * r21⁻¹)
          = (r11 * t11) * r21 * t11⁻¹ * r21⁻¹ := by group
      _ = t11 * (r11 * r21) * t11⁻¹ * r21⁻¹ := by rw [hr11_comm_t11]; group
      _ = t11 * r21 * (r11 * t11⁻¹) * r21⁻¹ := by rw [hr11_comm_r21]; group
      _ = t11 * r21 * (t11⁻¹ * r11) * r21⁻¹ := by
          have : r11 * t11⁻¹ = t11⁻¹ * r11 := by
            calc
              r11 * t11⁻¹ = t11⁻¹ * (t11 * r11) * t11⁻¹ := by group
              _ = t11⁻¹ * (r11 * t11) * t11⁻¹ := by rw [hr11_comm_t11]
              _ = t11⁻¹ * r11 := by group
          rw [this]
      _ = t11 * r21 * t11⁻¹ * (r11 * r21⁻¹) := by group
      _ = t11 * r21 * t11⁻¹ * (r21⁻¹ * r11) := by
          have : r11 * r21⁻¹ = r21⁻¹ * r11 := by
            calc
              r11 * r21⁻¹ = r21⁻¹ * (r21 * r11) * r21⁻¹ := by group
              _ = r21⁻¹ * (r11 * r21) * r21⁻¹ := by rw [hr11_comm_r21]
              _ = r21⁻¹ * r11 := by group
          rw [this]
      _ = (t11 * r21 * t11⁻¹ * r21⁻¹) * r11 := by group
  have hr11_comm_z : comm r11 z = 1 := by
    rw [comm_eq_one_iff_mul]
    have h_conj : r11 * (t11 * z * t11⁻¹) = (t11 * z * t11⁻¹) * r11 := by
      rw [ht11_z_eq, ← h4]
      exact hr11_comm_h4
    calc
      r11 * z = t11⁻¹ * ((t11 * r11) * z * t11⁻¹) * t11 := by group
      _ = t11⁻¹ * ((r11 * t11) * z * t11⁻¹) * t11 := by rw [hr11_comm_t11]
      _ = t11⁻¹ * (r11 * (t11 * z * t11⁻¹)) * t11 := by group
      _ = t11⁻¹ * ((t11 * z * t11⁻¹) * r11) * t11 := by rw [h_conj]
      _ = z * (t11⁻¹ * (r11 * t11)) := by group
      _ = z * (t11⁻¹ * (t11 * r11)) := by rw [hr11_comm_t11]
      _ = z * r11 := by group
  have hr21_comm_z : comm r21 z = 1 := by
    have hr21i : comm r21⁻¹ z = 1 := by rw [← h3, hr11_comm_z]
    have hmul : r21⁻¹ * z = z * r21⁻¹ := (comm_eq_one_iff_mul _ _).mp hr21i
    rw [comm_eq_one_iff_mul]
    calc
      r21 * z = r21 * (z * r21⁻¹) * r21 := by group
      _ = r21 * (r21⁻¹ * z) * r21 := by rw [hmul]
      _ = z * r21 := by group
  have ht11_z_ne : comm t11 z ≠ 1 := by
    intro ht11_z
    have ht21_z : comm t21⁻¹ z = 1 := by rw [← h6, ht11_z]
    have ht21_comm_z : t21 * z = z * t21 := by
      have hmul : t21⁻¹ * z = z * t21⁻¹ := (comm_eq_one_iff_mul _ _).mp ht21_z
      calc
        t21 * z = t21 * (z * t21⁻¹) * t21 := by group
        _ = t21 * (t21⁻¹ * z) * t21 := by rw [hmul]
        _ = z * t21 := by group
    have htr_ne : comm t11 r21 ≠ 1 := by
      rw [h4]
      intro hc
      apply hz
      calc
        z = t21 * (t21⁻¹ * z * t21) * t21⁻¹ := by group
        _ = t21 * 1 * t21⁻¹ := by rw [hc]
        _ = 1 := by group
    have hz_t11 : comm z t11 = 1 := comm_symm_one ht11_z
    have hz_r21 : comm z r21 = 1 := comm_symm_one hr21_comm_z
    have hr11_t11' : comm r11 t11 = 1 := hr11_t11
    have hrz := centralizer_pair_order_3 t11 r21 r11 z htr_ne hr11_t11' h1 hz_t11 hz_r21 hr11 hz
    have hz_t21_one : comm z t21 = 1 := (comm_eq_one_iff_mul _ _).mpr ht21_comm_z.symm
    have hr11_t21_one : comm r11 t21 = 1 := by
      rcases hrz with hrz | hrz
      · rw [← hrz]; exact hz_t21_one
      · have hr11' : r11 = z⁻¹ := by rw [hrz, inv_inv]
        rw [hr11']
        exact comm_symm_one (comm_inv_one (comm_symm_one hz_t21_one))
    rw [h2] at hr11_t21_one
    exact hz (inv_eq_one.mp hr11_t21_one)
  rcases mk_surj r11 with ⟨ar1, br1, sr1, kr1, hr11_eq⟩
  rcases mk_surj t11 with ⟨at1, bt1, st1, kt1, ht11_eq⟩
  rcases mk_surj r21 with ⟨ar2, br2, sr2, kr2, hr21_eq⟩
  rcases mk_surj t21 with ⟨at2, bt2, st2, kt2, ht21_eq⟩
  subst hr11_eq; subst ht11_eq; subst hr21_eq; subst ht21_eq
  have hz_form : ∃ za zb : K, z = mk za zb 1 0 := by
    have h2' := congrArg Inv.inv h2
    rw [inv_inv] at h2'
    rw [← h2', comm_mk, mk_one_inv]
    exact ⟨_, _, rfl⟩
  rcases hz_form with ⟨za, zb, rfl⟩
  by_cases hza : za = 0
  · subst hza
    have hzb : zb ≠ 0 := by
      intro hzb0
      apply hz
      rw [hzb0]
      rfl
    have hsr1 : sr1 = 1 := by
      rw [comm_eq_one_iff] at hr11_comm_z
      rcases units_zmod3_cases sr1 with rfl | rfl
      · rfl
      · exfalso
        have h0 : ((-1 : K) - 1) * zb = 0 := by simpa using hr11_comm_z.2
        rw [zmod3_neg_two] at h0
        exact hzb (by linear_combination h0)
    subst hsr1
    have hst1 : st1 = -1 := by
      rcases units_zmod3_cases st1 with rfl | rfl
      · exfalso
        apply ht11_z_ne
        rw [comm_eq_one_iff]
        simp
      · rfl
    subst hst1
    have hst2 : st2 = -1 := by
      rcases units_zmod3_cases st2 with rfl | rfl
      · exfalso
        apply ht11_z_ne
        rw [h6, mk_inv]
        rw [comm_eq_one_iff]
        simp
      · rfl
    subst hst2
    rw [comm_mk, mk_one_inv, mk_eq_iff] at h2
    have har1 : ar1 = 0 := by
      have h0 := h2.1
      simp only [Units.val_one, Units.val_neg, sub_self, zero_mul, zero_sub, neg_zero] at h0
      rw [zmod3_neg_two] at h0
      linear_combination -h0
    subst har1
    have hbr_eq1 : -br1 + kr1 * at2 = -zb := by
      have h0 := h2.2.1
      simp only [Units.val_one, Units.val_neg, sub_self, zero_mul, zero_sub, mul_zero,
        one_mul] at h0
      rw [zmod3_neg_two] at h0
      linear_combination h0
    rw [comm_eq_one_iff] at hr11_t11
    have hbr_eq2 : -br1 + kr1 * at1 = 0 := by
      have h0 := hr11_t11.2
      simp only [Units.val_one, Units.val_neg, sub_self, zero_mul, zero_sub, mul_zero,
        one_mul] at h0
      rw [zmod3_neg_two] at h0
      linear_combination h0
    have hat_eq : at2 = at1 := by
      rw [mk_inv, comm_mk, comm_mk, mk_eq_iff] at h5
      have h0 := h5.1
      simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, mul_zero] at h0
      rw [zmod3_neg_two] at h0
      linear_combination h0
    rw [hat_eq] at hbr_eq1
    exact hzb (by linear_combination hbr_eq1 - hbr_eq2)
  · have hr1z := hr11_comm_z
    rw [comm_eq_one_iff] at hr1z
    simp only [Units.val_one, sub_self, zero_mul, sub_zero, mul_zero] at hr1z
    have hsr1 : sr1 = 1 := by
      rcases units_zmod3_cases sr1 with rfl | rfl
      · rfl
      · exfalso
        have h0 : ((-1 : K) - 1) * za = 0 := by simpa using hr1z.1
        rw [zmod3_neg_two] at h0
        exact hza (by linear_combination h0)
    subst hsr1
    have hkr1 : kr1 = 0 := by
      have h0 : kr1 * za = 0 := by simpa using hr1z.2
      exact (mul_eq_zero.mp h0).resolve_right hza
    subst hkr1
    have hst1 : st1 = 1 := by
      rcases units_zmod3_cases st1 with rfl | rfl
      · rfl
      · exfalso
        rw [comm_eq_one_iff] at hr11_t11
        simp only [Units.val_one, Units.val_neg, sub_self, zero_mul, zero_sub, mul_zero] at hr11_t11
        rw [zmod3_neg_two] at hr11_t11
        have har1 : ar1 = 0 := by linear_combination -hr11_t11.1
        have hbr1 : br1 = 0 := by
          have h0 := hr11_t11.2
          rw [har1] at h0
          linear_combination -h0
        apply hr11
        rw [har1, hbr1]
        rfl
    subst hst1
    have hkt1 : kt1 ≠ 0 := by
      intro hkt10
      subst hkt10
      apply ht11_z_ne
      rw [comm_eq_one_iff]
      simp
    have har1 : ar1 = 0 := by
      rw [comm_eq_one_iff] at hr11_t11
      simp only [Units.val_one, sub_self, zero_mul, mul_zero, one_mul] at hr11_t11
      exact (mul_eq_zero.mp (by linear_combination -hr11_t11.2)).resolve_left hkt1
    subst har1
    have hst2 : st2 = 1 := by
      rw [mk_inv, comm_mk, comm_mk, mk_eq_iff] at h6
      have h0 := h6.1
      simp only [Units.val_one, sub_self, zero_mul, sub_zero] at h0
      rcases units_zmod3_cases st2 with rfl | rfl
      · rfl
      · exfalso
        have h1' : ((-1 : K) - 1) * za = 0 := by simpa using h0
        rw [zmod3_neg_two] at h1'
        exact hza (by linear_combination h1')
    subst hst2
    rw [comm_mk, mk_one_inv, mk_eq_iff] at h2
    have h0 := h2.1
    simp at h0
    exact hza h0

end OMA.S_mo_479127_proof

theorem OMA.solution : type_of% @OMA.S_mo_479127.main := by
  intro r11 t11 r12 t12 r21 t21 r22 t22 z
    hr11 ht11 hr12 ht12 hr21 ht21 hr22 ht22 hz hrel
  rcases hrel with
    ⟨h_r11_r22, h_r11_r21, h_r11_t22, h_r11_t21, h_r11_z,
     h_r12_r22, h_r12_r21, h_r12_t22, h_r12_t21, h_r12_z,
     h_t11_r22, h_t11_r21, h_t11_t22, h_t11_t21, h_t11_z,
     h_t12_r22, h_t12_r21, h_t12_t22, h_t12_t21, h_t12_z⟩
  have hrt : OMA.S_mo_479127.comm r11 t11 ≠ 1 :=
    OMA.S_mo_479127_proof.comm_r11_t11_ne_one r11 t11 r21 t21 z
      hr11 hz h_r11_r21 h_r11_t21 h_r11_z h_t11_r21 h_t11_t21 h_t11_z
  have h_r22_r11 := OMA.S_mo_479127_proof.comm_symm_one h_r11_r22
  have h_r22_t11 := OMA.S_mo_479127_proof.comm_symm_one h_t11_r22
  have h_t22_r11 := OMA.S_mo_479127_proof.comm_symm_one h_r11_t22
  have h_t22_t11 := OMA.S_mo_479127_proof.comm_symm_one h_t11_t22
  have h_eq := OMA.S_mo_479127_proof.centralizer_pair_order_3
    r11 t11 r22 t22 hrt h_r22_r11 h_r22_t11 h_t22_r11 h_t22_t11 hr22 ht22
  have h_r12_t22_one : OMA.S_mo_479127.comm r12 t22 = 1 := by
    rcases h_eq with rfl | rfl
    · exact h_r12_r22
    · exact OMA.S_mo_479127_proof.comm_inv_one h_r12_r22
  rw [h_r12_t22] at h_r12_t22_one
  exact hz (inv_eq_one.mp h_r12_t22_one)
